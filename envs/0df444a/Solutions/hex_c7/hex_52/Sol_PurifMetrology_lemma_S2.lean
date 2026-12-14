-- Prove2me | solution 1 for PurifMetrology.lemma_S2
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T05:11:16.222865+00:00
-- url     : https://prove2.me/submissions/84a44324-7eaa-48dd-b9ce-21a19022089a

import Mathlib
import Definitions.hex_32.hex_60.Def_PurifMetrology_paramC

namespace ZhouBasis
open Matrix PurifMetrology

/-- Extend a traceless Hermitian basis by the identity. Taking a real and an
imaginary copy yields coordinates for *all* complex matrices. On traceless
Hermitian inputs only the original real coordinates can be nonzero. -/
theorem span {r : ℕ} {H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ}
    (hH : IsTracelessHermitianBasis H) :
    ∃ f : Matrix (Fin r) (Fin r) ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin (r ^ 2 - 1)),
    ∀ A : Matrix (Fin r) (Fin r) ℂ, A.IsHermitian → A.trace = 0 →
      (∑ i, (f A i : ℂ) • H i) = A := by
  by_cases hr : r = 0
  · subst r
    exact ⟨0, fun _ _ _ => Subsingleton.elim _ _⟩
  let E := ℝ × (Fin (r ^ 2 - 1) → ℝ)
  let M := Matrix (Fin r) (Fin r) ℂ
  let S : E →ₗ[ℝ] M :=
    { toFun := fun x => x.1 • (1 : Matrix (Fin r) (Fin r) ℂ) + ∑ i, x.2 i • H i
      map_add' := by
        intro x y
        simp only [E, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := by
        intro a x
        simp only [E, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply,
          smul_add, Finset.smul_sum, smul_eq_mul, mul_smul] }
  have hh (x : E) : (S x).IsHermitian := by
    have hb (i) := (hH.1 i).eq
    simp [S, IsHermitian, conjTranspose_sum, hb]
  have hz (x : E) (hx : (S x).trace = 0) : x.1 = 0 := by
    have htr : (r : ℂ) ≠ 0 := by exact_mod_cast hr
    simpa [S, trace_sum, trace_smul, hH.2.1, Complex.real_smul, htr] using hx
  have hker (x : E) (hx : S x = 0) : x = 0 := by
    have h₁ := hz x (by rw [hx, trace_zero])
    have h₂ : ∑ i, x.2 i • H i = 0 := by simpa [S, h₁] using hx
    exact Prod.ext h₁ (funext (Fintype.linearIndependent_iff.mp hH.2.2 x.2 h₂))
  let T : E × E →ₗ[ℝ] M := S.comp (LinearMap.fst ℝ E E) +
    Complex.I • S.comp (LinearMap.snd ℝ E E)
  have hreal (x : E × E) (hx : (T x).IsHermitian) : S x.1 = T x ∧ S x.2 = 0 := by
    have hs : S x.1 + -(Complex.I • S x.2) = S x.1 + Complex.I • S x.2 := by
      change (S x.1 + Complex.I • S x.2)ᴴ = S x.1 + Complex.I • S x.2 at hx
      rwa [conjTranspose_add, conjTranspose_smul, (hh _).eq, (hh _).eq,
        Complex.star_def, Complex.conj_I, neg_smul] at hx
    have hzero : Complex.I • S x.2 = 0 := by
      ext i j : 1
      exact neg_eq_self.mp (congrArg (fun A => A i j) (add_left_cancel hs))
    exact ⟨(add_eq_left.mpr hzero).symm, (smul_eq_zero.mp hzero).resolve_left Complex.I_ne_zero⟩
  have hinj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr ?_
    intro x hx
    obtain ⟨ha,hb⟩ := hreal x (by rw [hx]; exact isHermitian_zero)
    exact Prod.ext (hker _ (ha.trans hx)) (hker _ hb)
  have hdim : Module.finrank ℝ (E × E) = Module.finrank ℝ M := by
    have hr2 : 0 < r * r := Nat.mul_pos (Nat.pos_of_ne_zero hr) (Nat.pos_of_ne_zero hr)
    simp [E, M, Module.finrank_prod, Module.finrank_matrix, Complex.finrank_real_complex, sq]
    omega
  let e := LinearEquiv.ofBijective T
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
  let f := (LinearMap.snd ℝ ℝ (Fin (r ^ 2 - 1) → ℝ)).comp
    ((LinearMap.fst ℝ E E).comp e.symm.toLinearMap)
  refine ⟨(WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp f, ?_⟩
  intro A hA htrace
  have he : T (e.symm A) = A := e.apply_symm_apply A
  have hre := (hreal (e.symm A) (by rw [he]; exact hA)).1.trans he
  have hscalar := hz (e.symm A).1 (by rw [hre]; exact htrace)
  change (∑ i, (((e.symm A).1.2 i) : ℂ) • H i) = A
  simpa only [S, LinearMap.coe_mk, AddHom.coe_mk, hscalar, zero_smul, zero_add,
    Complex.coe_smul] using hre

end ZhouBasis

namespace ZhouChart
open scoped Matrix.Norms.L2Operator Topology
open Matrix Filter NormedSpace PurifMetrology
noncomputable section

abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℂ
abbrev Params (r : ℕ) := EuclideanSpace ℝ (Fin (r ^ 2 - 1))

variable {r : ℕ}

lemma exp_local :
    (∃ S ∈ 𝓝 (0 : Mat r), Set.InjOn exp S) ∧
    Filter.map exp (𝓝 (0 : Mat r)) = 𝓝 (1 : Mat r) := by
  have hd : HasStrictFDerivAt exp
      ((ContinuousLinearEquiv.refl ℂ (Mat r)) : Mat r →L[ℂ] Mat r) 0 :=
    hasStrictFDerivAt_exp_zero
  let L := hd.toOpenPartialHomeomorph exp
  exact ⟨⟨L.source, L.open_source.mem_nhds hd.mem_toOpenPartialHomeomorph_source,
    L.injOn⟩, by simpa only [exp_zero] using hd.map_nhds_eq_of_equiv⟩

lemma exp_shift (z : ℂ) (X : Mat r) :
    exp (z • (1 : Mat r) + X) = Complex.exp z • exp X := by
  have hc : Commute (z • (1 : Mat r)) X := by
    rw [commute_iff_eq, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  have he := map_exp (algebraMap ℂ (Mat r)) (continuous_algebraMap _ _) z
  rw [← Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at he
  rw [Matrix.exp_add_of_commute _ _ hc, ← he, Matrix.smul_mul, one_mul]

lemma skew_near_zero :
    ∀ᶠ X : Mat r in 𝓝 0, star (exp X) * exp X = 1 → star X = -X := by
  obtain ⟨S, hS, hInj⟩ := (exp_local (r := r)).1
  have hn : Tendsto (fun X : Mat r => -X) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : Mat r))
  have hs : Tendsto (star : Mat r → Mat r) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_star.tendsto (0 : Mat r))
  filter_upwards [hn hS, hs hS] with X hX hX' h
  apply hInj hX' hX
  rw [← star_exp, Matrix.exp_neg, Matrix.inv_eq_left_inv h]

lemma mat_exp_continuous : Continuous (exp : Mat r → Mat r) := by
  rw [← continuousOn_univ, ← Metric.eball_top_eq_univ (0 : Mat r), ←
    expSeries_radius_eq_top ℂ (Mat r)]
  exact continuousOn_exp

set_option maxHeartbeats 900000 in
lemma traceless_near_zero [NeZero r] :
    ∀ᶠ p : Mat r × Mat r in 𝓝 0,
      p.1.trace = 0 → p.2.trace = 0 →
        ∀ z : ℂ, z ≠ 0 → exp p.1 = z • exp p.2 → p.1 = p.2 := by
  obtain ⟨S, hS, hInj⟩ := (exp_local (r := r)).1
  let c : Mat r × Mat r → ℂ := fun p => (exp p.1 * exp (-p.2)) 0 0
  have hc : Continuous c :=
    ((mat_exp_continuous.comp continuous_fst).mul
      (mat_exp_continuous.comp continuous_snd.neg)).matrix_elem 0 0
  have hc0 : c 0 = 1 := by simp [c]
  have hl : ContinuousAt (fun p => Complex.log (c p)) 0 := by
    exact hc.continuousAt.clog (hc0.symm ▸ Complex.one_mem_slitPlane)
  have ht : Tendsto (fun p : Mat r × Mat r => Complex.log (c p) • (1 : Mat r) + p.2)
      (𝓝 0) (𝓝 0) := by
    have hg : ContinuousAt (fun p : Mat r × Mat r => Complex.log (c p) • (1 : Mat r) + p.2) 0 :=
      (hl.smul continuousAt_const).add continuous_snd.continuousAt
    simpa [hc0] using hg.tendsto
  have hf : Tendsto (Prod.fst : Mat r × Mat r → Mat r) (𝓝 0) (𝓝 0) :=
    continuous_fst.tendsto _
  filter_upwards [hf hS, ht hS] with p h1 h2 hx hy z hz he
  have hz' : c p = z := by
    dsimp only [c]
    rw [he, Matrix.smul_mul, ← Matrix.exp_add_of_commute _ _ (Commute.refl p.2).neg_right,
      add_neg_cancel, exp_zero]
    simp
  have he' : p.1 = Complex.log (c p) • (1 : Mat r) + p.2 := by
    apply hInj h1 h2
    rw [exp_shift, hz', Complex.exp_log hz, he]
  have htr := congrArg Matrix.trace he'
  rw [hx, Matrix.trace_add, hy, add_zero, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul] at htr
  have hz0 := (mul_eq_zero.mp htr.symm).resolve_right (by exact_mod_cast NeZero.ne r)
  simpa only [hz0, zero_smul, zero_add] using he'

def gen (H : Fin (r ^ 2 - 1) → Mat r) (φ : Params r) : Mat r :=
  -Complex.I • ∑ i, (φ i : ℂ) • H i

set_option maxHeartbeats 900000 in
lemma local_unique [NeZero r]
    {H : Fin (r ^ 2 - 1) → Mat r} (hH : IsTracelessHermitianBasis H) :
    ∃ κ₄ : ℝ, 0 < κ₄ ∧ ∀ φ φ' : Params r,
      ‖φ‖ ≤ κ₄ → ‖φ'‖ ≤ κ₄ → PhaseEq (expChart H φ) (expChart H φ') → φ = φ' := by
  have hg : Continuous (gen H) := by
    unfold gen
    fun_prop
  have ht : ∀ φ, (gen H φ).trace = 0 := by
    intro φ
    simp [gen, Matrix.trace_smul, Matrix.trace_sum, hH.2.1]
  let f : Params r × Params r → Mat r × Mat r := fun p => (gen H p.1, gen H p.2)
  have hf : Tendsto f (𝓝 0) (𝓝 0) := by
    have h : Continuous f := (hg.comp continuous_fst).prodMk (hg.comp continuous_snd)
    have h0 : f 0 = 0 := by ext <;> simp [f, gen]
    simpa only [h0] using h.tendsto 0
  obtain ⟨k, hk, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (hf.eventually traceless_near_zero)
  refine ⟨k, hk, ?_⟩
  rintro φ φ' hφ hφ' ⟨α, hα⟩
  have hp : (φ, φ') ∈ Metric.closedBall (0 : Params r × Params r) k := by
    simpa [Metric.mem_closedBall, Prod.norm_def] using And.intro hφ hφ'
  have he : gen H φ = gen H φ' := h hp (ht φ) (ht φ') _ (Complex.exp_ne_zero _) hα
  have hm := congrArg (fun X : Mat r => Complex.I • X) he
  simp only [gen, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, Complex.coe_smul] at hm
  ext i
  exact Fintype.linearIndependent_iffₛ.mp hH.2.2 φ.ofLp φ'.ofLp hm i

def center (A : Mat r) : Mat r :=
  A - ((A.trace.re / r : ℝ) : ℂ) • (1 : Mat r)

lemma centered [NeZero r] {A : Mat r} (hA : A.IsHermitian) :
    (center A).IsHermitian ∧ (center A).trace = 0 := by
  have hre : (A.trace.re : ℂ) = A.trace := by
    apply Complex.conj_eq_iff_re.mp
    rw [← Complex.star_def, ← trace_conjTranspose, hA.eq]
  refine ⟨hA.sub (isHermitian_one.smul ?_), ?_⟩
  · simp [IsSelfAdjoint]
  · have hr : (r : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne r
    rw [center, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
      Complex.ofReal_div, Complex.ofReal_natCast, hre, div_mul_cancel₀ _ hr, sub_self]

lemma exp_decompose (X : Mat r) :
    PhaseEq (exp X) (exp (-Complex.I • center (Complex.I • X))) := by
  let β : ℝ := (Complex.I • X).trace.re / r
  refine ⟨-β, ?_⟩
  rw [← exp_shift]
  congr 1
  change X = ((↑(-β) : ℂ) * Complex.I) • (1 : Mat r) +
    -Complex.I • (Complex.I • X - (β : ℂ) • (1 : Mat r))
  rw [smul_sub, smul_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
    Complex.ofReal_neg, neg_mul, mul_comm (β : ℂ), neg_mul, add_sub_cancel]

set_option maxHeartbeats 900000 in
lemma local_cover [NeZero r] {H : Fin (r ^ 2 - 1) → Mat r}
    (hH : IsTracelessHermitianBasis H) {k : ℝ} (hk : 0 < k) :
    ∀ᶠ U : Mat r in 𝓝 1, star U * U = 1 →
      ∃ φ : Params r, ‖φ‖ < k ∧ PhaseEq U (expChart H φ) := by
  obtain ⟨f, hf⟩ := ZhouBasis.span hH
  let g : Mat r → Params r := fun X => f (center (Complex.I • X))
  have hc : Continuous (center : Mat r → Mat r) := by
    unfold center
    have ht : Continuous (fun A : Mat r => A.trace) := continuous_id.matrix_trace
    fun_prop
  have hi : Continuous (fun X : Mat r => Complex.I • X) := by fun_prop
  have hc' : Continuous g := f.continuous_of_finiteDimensional.comp (hc.comp hi)
  have hg : ∀ᶠ X in 𝓝 0, ‖g X‖ < k :=
    hc'.norm.continuousAt.eventually (gt_mem_nhds (by simpa [g, center] using hk))
  rw [← (exp_local (r := r)).2, Filter.eventually_map]
  filter_upwards [hg, skew_near_zero] with X hx hs hU
  have hA : (Complex.I • X).IsHermitian := by
    change star (Complex.I • X) = Complex.I • X
    rw [star_smul, hs hU, Complex.star_def, Complex.conj_I, neg_smul, smul_neg, neg_neg]
  obtain ⟨h1,h2⟩ := centered hA
  refine ⟨g X, hx, ?_⟩
  unfold expChart g
  rw [hf _ h1 h2]
  exact exp_decompose X

set_option maxHeartbeats 900000 in
lemma projective_cover [NeZero r] {H : Fin (r ^ 2 - 1) → Mat r}
    (hH : IsTracelessHermitianBasis H) {k : ℝ} (hk : 0 < k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U : Matrix.unitaryGroup (Fin r) ℂ,
      dPU (U : Mat r) 1 < δ → ∃ φ : Params r, ‖φ‖ < k ∧ PhaseEq (U : Mat r) (expChart H φ) := by
  obtain ⟨δ,hδ,hcov⟩ := Metric.eventually_nhds_iff.mp (local_cover hH hk)
  refine ⟨δ,hδ,?_⟩
  intro U hU
  obtain ⟨α,hα⟩ := exists_lt_of_ciInf_lt hU
  let a : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have ha : a ≠ 0 := Complex.exp_ne_zero _
  have hn : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I α
  have hs : star (a⁻¹) = a := by
    dsimp only [a]
    rw [← Complex.exp_neg, Complex.star_def, ← Complex.exp_conj, map_neg, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]
  let V : Mat r := a⁻¹ • (U : Mat r)
  have hv : star V * V = 1 := by
    unfold V
    rw [star_smul, hs, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ha,
      one_smul]
    exact U.property.1
  have hclose : dist V 1 < δ := by
    have he : V - (1 : Mat r) = a⁻¹ • ((U : Mat r) - a • (1 : Mat r)) := by
      rw [smul_sub, inv_smul_smul₀ ha]
    rw [dist_eq_norm, he, norm_smul, norm_inv, hn, inv_one, one_mul]
    exact hα
  obtain ⟨φ,hφ,β,hβ⟩ := hcov hclose hv
  refine ⟨φ,hφ, α + β, ?_⟩
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, mul_smul, ← hβ]
  exact (smul_inv_smul₀ ha (U : Mat r)).symm

theorem s2 {r : ℕ} (H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ)
    (hH : IsTracelessHermitianBasis H) :
    (∃ κ₄ : ℝ, 0 < κ₄ ∧ ∀ φ φ' : EuclideanSpace ℝ (Fin (r ^ 2 - 1)),
      ‖φ‖ ≤ κ₄ → ‖φ'‖ ≤ κ₄ → PhaseEq (expChart H φ) (expChart H φ') → φ = φ') ∧
    (∀ κ₃ : ℝ, 0 < κ₃ → ∃ κ₂ : ℝ, 0 < κ₂ ∧
      ∀ U : Matrix.unitaryGroup (Fin r) ℂ, dPU (U : Matrix (Fin r) (Fin r) ℂ) 1 < κ₂ →
        ∃ φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1)), ‖φ‖ < κ₃ ∧
          PhaseEq (U : Matrix (Fin r) (Fin r) ℂ) (expChart H φ)) := by
  by_cases hr : r = 0
  · subst r
    constructor
    · refine ⟨1, one_pos, fun _ _ _ _ _ => ?_⟩
      ext i
      exact Fin.elim0 i
    · intro κ hκ
      refine ⟨1, one_pos, fun U _ => ⟨0, by simpa using hκ, 0, ?_⟩⟩
      ext i
      exact Fin.elim0 i
  · have : NeZero r := ⟨hr⟩
    exact ⟨local_unique hH, fun _ hk => projective_cover hH hk⟩

end
end ZhouChart

open PurifMetrology Matrix

theorem solution {r : ℕ} (H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ)
    (hH : IsTracelessHermitianBasis H) :
    (∃ κ₄ : ℝ, 0 < κ₄ ∧ ∀ φ φ' : EuclideanSpace ℝ (Fin (r ^ 2 - 1)),
      ‖φ‖ ≤ κ₄ → ‖φ'‖ ≤ κ₄ → PhaseEq (expChart H φ) (expChart H φ') → φ = φ') ∧
    (∀ κ₃ : ℝ, 0 < κ₃ → ∃ κ₂ : ℝ, 0 < κ₂ ∧
      ∀ U : Matrix.unitaryGroup (Fin r) ℂ, dPU (U : Matrix (Fin r) (Fin r) ℂ) 1 < κ₂ →
        ∃ φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1)), ‖φ‖ < κ₃ ∧
          PhaseEq (U : Matrix (Fin r) (Fin r) ℂ) (expChart H φ)) := by
  exact ZhouChart.s2 H hH
