-- Prove2me | solution 1 for PurifMetrology.lemma_S3
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T05:12:27.778678+00:00
-- url     : https://prove2.me/submissions/7035d17c-afe2-4186-87c4-e1daae6caadf

import Mathlib
import Definitions.hex_ad.hex_ee.Def_PurifMetrology_Regularity
import Definitions.hex_32.hex_60.Def_PurifMetrology_paramC

namespace ZhouTrace
open Matrix
variable {m d r : ℕ}

/-- Summing over the environment contracts the two columns of the unitary. -/
theorem traceColumns (U : Matrix.unitaryGroup (Fin r) ℂ) (X Y : Fin r → ℂ) :
    (∑ c, (∑ j, X j * U.val c j) * star (∑ k, Y k * U.val c k)) =
    ∑ j, X j * star (Y j) := by
  simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun j => ?_
  rw [Finset.sum_comm]
  trans ∑ k, (X k * star (Y j)) * ((1 : Matrix (Fin r) (Fin r) ℂ) j k)
  · rw [← Matrix.UnitaryGroup.star_mul_self U]
    refine Fintype.sum_congr _ _ fun k => ?_
    simp only [Matrix.mul_apply, Matrix.star_apply, Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun c => ?_
    ring
  · simp [Matrix.one_apply]

open PurifMetrology
variable {S : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {θ : EuclideanSpace ℝ (Fin m)}

/-- The marginal of the purification is independent of the environmental unitary. -/
theorem partialTrace (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (U : Matrix.unitaryGroup (Fin r) ℂ) (a b : Fin d) :
    (∑ c, purU hrd lam e θ U (a,c) * star (purU hrd lam e θ U (b,c))) = ρ θ a b := by
  let X (x : Fin d) (j : Fin r) :=
    (Real.sqrt (lam (Fin.castLE hrd j) θ) : ℂ) * e (Fin.castLE hrd j) θ x
  refine (traceColumns U (X a) (X b)).trans ?_
  rw [hS.decomp θ hθ, Matrix.sum_apply]
  apply Fintype.sum_of_injective (Fin.castLE hrd) (Fin.castLE_injective hrd)
  · intro i hi
    have hz : r ≤ i.val := by
      by_contra! h
      exact hi ⟨⟨i.val,h⟩,rfl⟩
    simp [hS.zero θ hθ i hz]
  · intro j
    have hpos := hS.pos θ hθ (Fin.castLE hrd j) j.isLt
    have hs : (Real.sqrt (lam (Fin.castLE hrd j) θ) : ℂ) ^ 2 = lam (Fin.castLE hrd j) θ := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le]
    simp only [X, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
      star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [← hs]
    ring

/-- Project onto one eigenvector on the system side to isolate a column of the
environmental coefficient matrix. -/
theorem recover (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (U : Matrix (Fin r) (Fin r) ℂ) (c j : Fin r) :
    (∑ a, star (e (Fin.castLE hrd j) θ a) * purU hrd lam e θ U (a,c)) =
      (Real.sqrt (lam (Fin.castLE hrd j) θ) : ℂ) * U c j := by
  simp only [purU, Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ k : Fin r, (Real.sqrt (lam (Fin.castLE hrd k) θ) : ℂ) * U c k *
      (star (e (Fin.castLE hrd j) θ) ⬝ᵥ e (Fin.castLE hrd k) θ)
  · refine Fintype.sum_congr _ _ fun k => ?_
    simp only [dotProduct, Finset.mul_sum, Pi.star_apply]
    refine Fintype.sum_congr _ _ fun a => ?_
    ring
  · simp [hS.orthonormal θ hθ, (Fin.castLE_injective hrd).eq_iff]

/-- No phase information beyond the overall phase is lost by purification. -/
theorem phaseEq (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    {U V : Matrix (Fin r) (Fin r) ℂ}
    (hphase : PhaseEq (purU hrd lam e θ U) (purU hrd lam e θ V)) :
    PhaseEq U V := by
  obtain ⟨α, hα⟩ := hphase
  refine ⟨α, ?_⟩
  apply Matrix.ext
  intro c j
  have hpos := hS.pos θ hθ (Fin.castLE hrd j) j.isLt
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hpos).ne')
  rw [← recover hrd hS hθ U c j, hα, Matrix.smul_apply, smul_eq_mul,
    mul_left_comm, ← recover hrd hS hθ V c j]
  simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  refine Fintype.sum_congr _ _ fun a => ?_
  ring

/-- The trace condition normalizes the purified vector. -/
theorem norm (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (U : Matrix.unitaryGroup (Fin r) ℂ) :
    star (purU hrd lam e θ U) ⬝ᵥ purU hrd lam e θ U = 1 := by
  rw [dotProduct, Fintype.sum_prod_type]
  refine Eq.trans ?_ (hS.trace_one θ hθ)
  refine Fintype.sum_congr _ _ fun a => ?_
  refine Eq.trans ?_ (partialTrace hrd hS hθ U a a)
  refine Fintype.sum_congr _ _ fun c => ?_
  exact mul_comm _ _

/-- Global phase cancels when tracing out the environment. -/
theorem rho_eq (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    {θ₀ : EuclideanSpace ℝ (Fin m)} (hθ₀ : θ₀ ∈ S)
    (U U₀ : Matrix.unitaryGroup (Fin r) ℂ)
    (hphase : PhaseEq (purU hrd lam e θ U) (purU hrd lam e θ₀ U₀)) : ρ θ = ρ θ₀ := by
  obtain ⟨α, hα⟩ := hphase
  let z := Complex.exp ((α : ℂ) * Complex.I)
  have hz : z * star z = 1 := by
    simp [Complex.mul_conj', z, Complex.norm_exp_ofReal_mul_I]
  apply Matrix.ext
  intro a b
  rw [← partialTrace hrd hS hθ U a b, ← partialTrace hrd hS hθ₀ U₀ a b, hα]
  refine Fintype.sum_congr _ _ fun c => ?_
  simp only [Pi.smul_apply, smul_eq_mul, star_mul]
  calc
    _ = (z * star z) * (purU hrd lam e θ₀ U₀ (a,c) * star (purU hrd lam e θ₀ U₀ (b,c))) := by
      unfold z
      ring
    _ = _ := by rw [hz, one_mul]

end ZhouTrace

namespace ZhouCompact
open Matrix
open scoped Matrix.Norms.L2Operator

theorem unitaryCompact (r : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin r) ℂ) := by
  let M := Matrix (Fin r) (Fin r) ℂ
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : M) (‖(1 : M)‖ + 1)).of_isClosed_subset
    isClosed_unitary ?_
  intro U hU
  rw [Metric.mem_closedBall, dist_zero_right]
  have h : star U * U = 1 := hU.1
  have e : ‖star U * U‖ = ‖U‖ * ‖U‖ := CStarRing.norm_star_mul_self
  rw [h] at e
  change ‖U‖ ≤ ‖(1 : Matrix (Fin r) (Fin r) ℂ)‖ + 1
  nlinarith [sq_nonneg (‖U‖ - 1)]

end ZhouCompact

namespace ZhouS1
open Matrix PurifMetrology
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The residual after projecting onto a unit vector has squared norm equal to
the infidelity. In particular, nonpositive infidelity forces equal rays. -/
theorem ray {n : Type*} [Fintype n] (u v : n → ℂ) (hu : star u ⬝ᵥ u = 1)
    (hv : star v ⬝ᵥ v = 1) (hf : infidelity u v ≤ 0) : PhaseEq u v := by
  let z := star v ⬝ᵥ u
  have hz : star u ⬝ᵥ v = star z := Matrix.star_dotProduct _ _
  have h : star (u - z • v) ⬝ᵥ (u - z • v) = (infidelity u v : ℂ) := by
    rw [star_sub, star_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, hu, hv, hz]
    simp only [infidelity, hz, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.sq_norm, Complex.normSq_eq_conj_mul_self, Complex.star_def, starRingEnd_self_apply]
    change 1 - z * (starRingEnd ℂ) z - ((starRingEnd ℂ) z * z -
      (starRingEnd ℂ) z * (z * 1)) = _
    ring
  have hn := dotProduct_star_self_nonneg (u - z • v)
  rw [h] at hn
  have hf0 : infidelity u v = 0 := le_antisymm hf (Complex.nonneg_iff.mp hn).1
  rw [hf0, Complex.ofReal_zero, dotProduct_star_self_eq_zero, sub_eq_zero] at h
  rw [infidelity, hz, norm_star] at hf0
  have hz1 : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have ha := Complex.norm_mul_exp_arg_mul_I z
  rw [hz1, Complex.ofReal_one, one_mul] at ha
  exact ⟨z.arg, by rw [ha, h]⟩

/-- If a continuous loss is strictly positive on all bad pairs, compactness
gives a positive uniform threshold, also when there are no bad pairs. -/
theorem uniform {X : Type*} [TopologicalSpace X] {K : Set X}
    (hk : IsCompact K) {F : X → ℝ} (hc : ContinuousOn F K)
    {P : X → Prop} (ho : IsOpen {x | P x})
    (he : ∀ x ∈ K, F x ≤ 0 → P x) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ K, F x < η → P x := by
  obtain ⟨η,hη,h⟩ := (hk.inter_right ho.isClosed_compl).exists_forall_le'
    (hc.mono Set.inter_subset_left) (a := 0)
    (fun x hx => lt_of_not_ge fun hle => hx.2 (he x hx.1 hle))
  exact ⟨η,hη,fun x hx hlt => by_contra fun hn => hlt.not_ge (h x ⟨hx,hn⟩)⟩

abbrev ParamU (m r : ℕ) := EuclideanSpace ℝ (Fin m) × Matrix.unitaryGroup (Fin r) ℂ

theorem s1 {m d r : ℕ} (hrd : r ≤ d)
    (Θ Θd : Set (EuclideanSpace ℝ (Fin m)))
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (hA : AppendixA_Thm2 Θ Θd ρ r lam e) :
    ∀ κ₁ : ℝ, 0 < κ₁ → ∃ η : ℝ, 0 < η ∧
      ∀ θ ∈ closure Θ, ∀ θ₀ ∈ closure Θ, ∀ U U₀ : Matrix.unitaryGroup (Fin r) ℂ,
        infidelity (purU hrd lam e θ U) (purU hrd lam e θ₀ U₀) < η →
          ‖θ - θ₀‖ < κ₁ ∧ dPU (U : Matrix (Fin r) (Fin r) ℂ) U₀ < κ₁ := by
  intro κ hκ
  let K : Set (ParamU m r) := closure Θ ×ˢ Set.univ
  let v := fun p : ParamU m r => purU hrd lam e p.1 p.2
  let F := fun p : (ParamU m r) × (ParamU m r) => infidelity (v p.1) (v p.2)
  let P := fun p : (ParamU m r) × (ParamU m r) => ‖p.1.1 - p.2.1‖ < κ ∧
    ∃ a : ℝ, ‖p.1.2.val - Complex.exp ((a : ℂ) * Complex.I) • p.2.2.val‖ < κ
  have := ZhouCompact.unitaryCompact r
  have hK : IsCompact K := hA.isBounded.isCompact_closure.prod isCompact_univ
  have hS := hA.regular.spectral
  have hv (i : Fin d × Fin r) : ContinuousOn (fun p : ParamU m r => v p i) K := by
    refine continuousOn_finsetSum _ fun j _ => ?_
    have hmap : Set.MapsTo (fun p : ParamU m r => p.1) K Θd := fun _ hp => hA.closure_subset hp.1
    have hl := (hS.smooth_lam (Fin.castLE hrd j)).continuousOn.comp
      continuous_fst.continuousOn hmap
    have he := (hS.smooth_e (Fin.castLE hrd j) i.1).continuousOn.comp
      continuous_fst.continuousOn hmap
    exact ((Complex.continuous_ofReal.comp_continuousOn (hl.sqrt)).mul he).mul
      ((Matrix.entryLinearMap ℝ ℂ i.2 j).toContinuousLinearMap.continuous.comp
        (continuous_subtype_val.comp continuous_snd)).continuousOn
  have hc : ContinuousOn F (K ×ˢ K) := by
    unfold F infidelity dotProduct
    refine continuousOn_const.sub (ContinuousOn.pow (ContinuousOn.norm ?_) _)
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact ((hv i).comp continuous_fst.continuousOn (fun _ hp => hp.1)).star.mul
      ((hv i).comp continuous_snd.continuousOn (fun _ hp => hp.2))
  have ho : IsOpen {x | P x} := by
    simp only [P, Set.ofPred_and, Set.ofPred_exists]
    exact (isOpen_lt (by unfold ParamU; fun_prop) continuous_const).inter
      (isOpen_iUnion fun a => isOpen_lt (by unfold ParamU; fun_prop) continuous_const)
  have he : ∀ p ∈ K ×ˢ K, F p ≤ 0 → P p := by
    rintro ⟨⟨θ,U⟩,⟨θ₀,U₀⟩⟩ hp hf
    have hθ : θ ∈ Θd := hA.closure_subset hp.1.1
    have hθ₀ : θ₀ ∈ Θd := hA.closure_subset hp.2.1
    have hr := ray _ _ (ZhouTrace.norm hrd hS hθ U) (ZhouTrace.norm hrd hS hθ₀ U₀) hf
    have heq := hA.regular.injective hθ hθ₀ (ZhouTrace.rho_eq hrd hS hθ hθ₀ U U₀ hr)
    subst θ₀
    obtain ⟨a, ha⟩ := ZhouTrace.phaseEq hrd hS hθ hr
    exact ⟨by simpa using hκ, a, by simpa [ha] using hκ⟩
  obtain ⟨η,hη,h⟩ := uniform (hK.prod hK) hc ho he
  refine ⟨η,hη,?_⟩
  intro θ hθ θ₀ hθ₀ U U₀ hf
  obtain ⟨ht,a,ha⟩ := h ((θ,U),(θ₀,U₀)) ⟨⟨hθ,Set.mem_univ _⟩,⟨hθ₀,Set.mem_univ _⟩⟩ hf
  refine ⟨ht, lt_of_le_of_lt (ciInf_le ?_ a) ?_⟩
  · exact ⟨0, by rintro _ ⟨b,rfl⟩; exact norm_nonneg _⟩
  · rwa [opNorm, ← Matrix.cstar_norm_def]

end ZhouS1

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

namespace ZhouLocal
open Matrix PurifMetrology
variable {m d r k : ℕ}

/-- The projective distance from a relative unitary to the identity is the
distance from the original unitary to the chart center. -/
theorem dPU_relative (U Uc : Matrix.unitaryGroup (Fin r) ℂ) :
    dPU (U * Uc⁻¹).val 1 = dPU U.val Uc.val := by
  unfold dPU
  refine iInf_congr fun α => ?_
  rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.inv_val]
  have hv : Uc.val * star Uc.val = 1 := Matrix.mem_unitaryGroup_iff.mp Uc.property
  rw [show U.val * star Uc.val - Complex.exp ((α : ℂ) * Complex.I) • (1 : Matrix (Fin r) (Fin r) ℂ)
      = (U.val - Complex.exp ((α : ℂ) * Complex.I) • Uc.val) * star Uc.val by
        rw [sub_mul, Matrix.smul_mul, hv]]
  unfold opNorm
  rw [map_mul]
  apply CStarRing.norm_mul_mem_unitary
  constructor
  · rw [← map_star, star_star, ← map_mul, hv, map_one]
  · rw [← map_star, star_star, ← map_mul, Matrix.UnitaryGroup.star_mul_self, map_one]

theorem joined_norm (θ θc : EuclideanSpace ℝ (Fin m)) (φ : EuclideanSpace ℝ (Fin k)) :
    ‖joinParam θ φ - joinParam θc 0‖ ^ 2 = ‖θ - θc‖ ^ 2 + ‖φ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [joinParam]

theorem phase_lift (hrd : r ≤ d)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (θ : EuclideanSpace ℝ (Fin m))
    {U V : Matrix (Fin r) (Fin r) ℂ} (h : PhaseEq U V) :
    PhaseEq (purU hrd lam e θ U) (purU hrd lam e θ V) := by
  obtain ⟨α, rfl⟩ := h
  refine ⟨α, ?_⟩
  funext p
  simp only [purU, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun j => ?_
  ring

theorem phase_from_relative (U Uc : Matrix.unitaryGroup (Fin r) ℂ)
    {A : Matrix (Fin r) (Fin r) ℂ} (h : PhaseEq (U * Uc⁻¹).val A) :
    PhaseEq U.val (A * Uc.val) := by
  obtain ⟨α, hα⟩ := h
  refine ⟨α, ?_⟩
  rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.inv_val] at hα
  rw [← Matrix.smul_mul, ← hα, mul_assoc, Matrix.UnitaryGroup.star_mul_self, mul_one]

theorem phase_cancel (U Uc : Matrix.unitaryGroup (Fin r) ℂ)
    {A B : Matrix (Fin r) (Fin r) ℂ}
    (hA : PhaseEq U.val (A * Uc.val)) (hB : PhaseEq U.val (B * Uc.val)) : PhaseEq A B := by
  obtain ⟨α, hα⟩ := hA
  obtain ⟨β, hβ⟩ := hB
  have hv : Uc.val * star Uc.val = 1 := Matrix.mem_unitaryGroup_iff.mp Uc.property
  have h := congrArg (fun M => M * star Uc.val) (hα.symm.trans hβ)
  simp only [Matrix.smul_mul, mul_assoc, hv, mul_one] at h
  refine ⟨β - α, ?_⟩
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, div_eq_inv_mul, ← smul_smul, ← h,
    inv_smul_smul₀ (Complex.exp_ne_zero _)]

/-- Use the local chart on the relative unitary. Existence requires the small
radius conclusion of S2. Uniqueness holds throughout the given injectivity
radius, by projecting onto the system eigenvectors. -/
theorem s3 {m d r : ℕ} (hrd : r ≤ d)
    (Θ Θd : Set (EuclideanSpace ℝ (Fin m)))
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (hA : AppendixA_Thm2 Θ Θd ρ r lam e)
    (H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ)
    (s1 : ∀ κ₁ : ℝ, 0 < κ₁ → ∃ η : ℝ, 0 < η ∧
      ∀ θ ∈ closure Θ, ∀ θ₀ ∈ closure Θ, ∀ U U₀ : Matrix.unitaryGroup (Fin r) ℂ,
        infidelity (purU hrd lam e θ U) (purU hrd lam e θ₀ U₀) < η →
          ‖θ - θ₀‖ < κ₁ ∧ dPU (U : Matrix (Fin r) (Fin r) ℂ) U₀ < κ₁)
    (s2 : (∃ κ₄ : ℝ, 0 < κ₄ ∧ ∀ φ φ' : EuclideanSpace ℝ (Fin (r ^ 2 - 1)),
        ‖φ‖ ≤ κ₄ → ‖φ'‖ ≤ κ₄ → PhaseEq (expChart H φ) (expChart H φ') → φ = φ') ∧
      (∀ κ₃ : ℝ, 0 < κ₃ → ∃ κ₂ : ℝ, 0 < κ₂ ∧
        ∀ U : Matrix.unitaryGroup (Fin r) ℂ, dPU (U : Matrix (Fin r) (Fin r) ℂ) 1 < κ₂ →
          ∃ φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1)), ‖φ‖ < κ₃ ∧
            PhaseEq (U : Matrix (Fin r) (Fin r) ℂ) (expChart H φ))) :
    ∀ κ₄ : ℝ, 0 < κ₄ →
      (∀ φ φ' : EuclideanSpace ℝ (Fin (r ^ 2 - 1)),
        ‖φ‖ ≤ κ₄ → ‖φ'‖ ≤ κ₄ → PhaseEq (expChart H φ) (expChart H φ') → φ = φ') →
      ∀ κ : ℝ, 0 < κ → κ < κ₄ → ∃ η : ℝ, 0 < η ∧
        ∀ θ ∈ closure Θ, ∀ θc ∈ closure Θ, ∀ U Uc : Matrix.unitaryGroup (Fin r) ℂ,
          infidelity (purU hrd lam e θ U) (purU hrd lam e θc Uc) < η →
            ∃! φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1)),
              ‖joinParam θ φ - joinParam θc 0‖ < κ ∧
                PhaseEq (purU hrd lam e θ U) (purC hrd lam e H Uc θ φ) := by
  intro κ₄ _ hinj κ hk hsmall
  obtain ⟨κ₂, h₂, hchart⟩ := s2.2 (κ / 2) (half_pos hk)
  obtain ⟨η, hη, hnear⟩ := s1 (min (κ / 2) κ₂) (lt_min (half_pos hk) h₂)
  refine ⟨η, hη, ?_⟩
  intro θ hθ θc hθc U Uc hf
  obtain ⟨hθnear, hUnear⟩ := hnear θ hθ θc hθc U Uc hf
  have hθhalf := (lt_min_iff.mp hθnear).1
  have hd : dPU (U * Uc⁻¹).val 1 < κ₂ := by
    rw [dPU_relative]
    exact (lt_min_iff.mp hUnear).2
  obtain ⟨φ, hφ, hrel⟩ := hchart (U * Uc⁻¹) hd
  have hphase := phase_from_relative U Uc hrel
  refine ⟨φ, ⟨?_, phase_lift hrd lam e θ hphase⟩, ?_⟩
  · have ht := pow_lt_pow_left₀ hθhalf (norm_nonneg _) (by decide : 2 ≠ 0)
    have hp := pow_lt_pow_left₀ hφ (norm_nonneg _) (by decide : 2 ≠ 0)
    nlinarith [joined_norm θ θc φ, sq_nonneg κ]
  · rintro φ' ⟨hjoin, hphase'⟩
    have hφ' : ‖φ'‖ < κ := by
      have hb := pow_lt_pow_left₀ hjoin (norm_nonneg _) (by decide : 2 ≠ 0)
      rw [joined_norm] at hb
      nlinarith [sq_nonneg ‖θ - θc‖, norm_nonneg φ']
    apply hinj φ' φ (hφ'.le.trans hsmall.le) (by linarith)
    exact phase_cancel U Uc
      (ZhouTrace.phaseEq hrd hA.regular.spectral (hA.closure_subset hθ) hphase') hphase

end ZhouLocal

open PurifMetrology Matrix

theorem solution {m d r : ℕ} (hrd : r ≤ d)
    (Θ Θd : Set (EuclideanSpace ℝ (Fin m)))
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (hA : AppendixA_Thm2 Θ Θd ρ r lam e)
    (H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ) (hH : IsTracelessHermitianBasis H) :
    ∀ κ₄ : ℝ, 0 < κ₄ →
      (∀ φ φ' : EuclideanSpace ℝ (Fin (r ^ 2 - 1)),
        ‖φ‖ ≤ κ₄ → ‖φ'‖ ≤ κ₄ → PhaseEq (expChart H φ) (expChart H φ') → φ = φ') →
      ∀ κ : ℝ, 0 < κ → κ < κ₄ → ∃ η : ℝ, 0 < η ∧
        ∀ θ ∈ closure Θ, ∀ θc ∈ closure Θ, ∀ U Uc : Matrix.unitaryGroup (Fin r) ℂ,
          infidelity (purU hrd lam e θ U) (purU hrd lam e θc Uc) < η →
            ∃! φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1)),
              ‖joinParam θ φ - joinParam θc 0‖ < κ ∧
                PhaseEq (purU hrd lam e θ U) (purC hrd lam e H Uc θ φ) := by
  exact ZhouLocal.s3 hrd Θ Θd ρ lam e hA H
    (ZhouS1.s1 hrd Θ Θd ρ lam e hA) (ZhouChart.s2 H hH)
