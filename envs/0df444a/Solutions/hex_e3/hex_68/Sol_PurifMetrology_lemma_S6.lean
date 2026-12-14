-- Prove2me | solution 1 for PurifMetrology.lemma_S6
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T05:16:54.040977+00:00
-- url     : https://prove2.me/submissions/d8b27da4-5baf-47f7-b767-2313c257ab03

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

namespace ZhouQfi
open Matrix PurifMetrology

/-- In the spectral basis the differentiated projector equation forces every
nonzero entry of the first derivative to have eigenvalue sum exactly one. -/
theorem qfim_eq {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    {A : EuclideanSpace ℝ ι → Matrix n n ℂ} {x : EuclideanSpace ℝ ι}
    (h : (A x).IsHermitian) (i j : ι)
    (hi : pderiv A x i * A x + A x * pderiv A x i = pderiv A x i) :
    qfim A x i j = 2 * (pderiv A x i * pderiv A x j).trace.re := by
  let T := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) (star h.eigenvectorUnitary)
  have he (M : Matrix n n ℂ) (k l : n) :
      star (WithLp.ofLp (h.eigenvectorBasis k)) ⬝ᵥ (M *ᵥ WithLp.ofLp (h.eigenvectorBasis l)) =
        T M k l := by
    unfold T
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.mul_assoc]
    rfl
  have ht (M : Matrix n n ℂ) : (T M).trace = M.trace := by
    unfold T
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.trace_mul_cycle, h.eigenvectorUnitary.2.2,
      Matrix.one_mul]
  have hd : T (A x) = diagonal (RCLike.ofReal ∘ h.eigenvalues) :=
    h.conjStarAlgAut_star_eigenvectorUnitary
  have ha := congrArg (fun M => T M) hi
  simp only [map_add, map_mul, hd] at ha
  rw [qfim, dif_pos h, of_apply, ← ht (pderiv A x i * pderiv A x j), map_mul]
  simp only [he, trace, diag_apply, Matrix.mul_apply, Complex.re_sum]
  apply congrArg (fun t : ℝ => 2 * t)
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases hz : T (pderiv A x i) k l = 0
  · simp [hz]
  have hb := congrArg (fun M => M k l) ha
  simp only [Matrix.add_apply, mul_diagonal, diagonal_mul, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal] at hb
  have hs : h.eigenvalues k + h.eigenvalues l = 1 := by
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ hz
    rw [Complex.ofReal_add, Complex.ofReal_one, one_mul, add_mul, add_comm,
      mul_comm (h.eigenvalues l : ℂ)]
    exact hb
  simp [hs]

open Filter Topology

theorem idem_deriv_line {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    (A : EuclideanSpace ℝ ι → Matrix n n ℂ) (x : EuclideanSpace ℝ ι) (i : ι)
    (h : ∀ᶠ y in 𝓝 x, A y * A y = A y)
    (hd : ∀ a b, LineDifferentiableAt ℝ (fun y => A y a b) x (EuclideanSpace.single i 1)) :
    pderiv A x i * A x + A x * pderiv A x i = pderiv A x i := by
  let v := EuclideanSpace.single i (1 : ℝ)
  have h₁ (a b) : HasDerivAt (fun t : ℝ => A (x + t • v) a b) (pderiv A x i a b) 0 :=
    (hd a b).hasLineDerivAt
  ext a b : 1
  have h₂ : HasLineDerivAt ℝ (fun y => (A y * A y) a b)
      ((pderiv A x i * A x + A x * pderiv A x i) a b) x v := by
    simp only [HasLineDerivAt, Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    apply HasDerivAt.fun_sum
    intro c _
    simpa only [zero_smul, add_zero] using (h₁ a c).fun_mul (h₁ c b)
  have he : (fun y => A y a b) =ᶠ[𝓝 x] (fun y => (A y * A y) a b) := by
    filter_upwards [h] with y hy
    exact congrArg (fun M => M a b) hy.symm
  exact (h₂.congr_of_eventuallyEq he).lineDeriv.symm

theorem idem_deriv {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    (A : EuclideanSpace ℝ ι → Matrix n n ℂ) (x : EuclideanSpace ℝ ι) (i : ι)
    (h : ∀ᶠ y in 𝓝 x, A y * A y = A y)
    (hd : ∀ a b, DifferentiableAt ℝ (fun y => A y a b) x) :
    pderiv A x i * A x + A x * pderiv A x i = pderiv A x i :=
  idem_deriv_line A x i h fun a b => (hd a b).lineDifferentiableAt

end ZhouQfi

namespace ZhouQfi
open Matrix PurifMetrology
open scoped ComplexOrder

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    {A : EuclideanSpace ℝ ι → Matrix n n ℂ} {x : EuclideanSpace ℝ ι}

/-- For a projector model the Fisher quadratic form is a squared Frobenius
norm. Linear independence of the derivative matrices makes it positive. -/
theorem posDef (h : (A x).IsHermitian)
    (hi : ∀ i, pderiv A x i * A x + A x * pderiv A x i = pderiv A x i)
    (hD : ∀ i, (pderiv A x i).IsHermitian)
    (hinj : ∀ c : ι → ℝ, (∑ i, c i • pderiv A x i) = 0 → c = 0) :
    (qfim A x).PosDef := by
  have hq (i j : ι) := qfim_eq h i j (hi i)
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.IsHermitian.ext ?_, ?_⟩
  · intro i j
    rw [hq, hq, star_trivial, trace_mul_comm]
  intro c hc
  let D := ∑ i, c i • pderiv A x i
  have hDne : D ≠ 0 := fun hz => hc (hinj c hz)
  have hDs : Dᴴ = D := by
    simp [D, Matrix.conjTranspose_sum, fun i => (hD i).eq]
  have htr : 0 < (Dᴴ * D).trace :=
    lt_of_le_of_ne (Matrix.posSemidef_conjTranspose_mul_self D).trace_nonneg
      (Ne.symm (mt Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hDne))
  have hpos := Complex.pos_iff.mp htr |>.1
  rw [hDs] at hpos
  suffices he : star c ⬝ᵥ qfim A x *ᵥ c = 2 * (D * D).trace.re by
    rw [he]
    exact mul_pos (by norm_num) hpos
  simp only [D, dotProduct, mulVec, Pi.star_apply, star_trivial, hq, Finset.sum_mul,
    Finset.mul_sum, smul_mul_assoc, mul_smul_comm, trace_sum, trace_smul, Complex.re_sum,
    Complex.smul_re, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [trace_mul_comm]
  ring

/-- No rank condition is needed in this direction. A linear dependence of
the state derivatives is also a dependence of the columns of the QFIM. -/
theorem injective (hp : (qfim A x).PosDef) (c : ι → ℝ)
    (hc : (∑ i, c i • pderiv A x i) = 0) : c = 0 := by
  by_contra hn
  apply (hp.dotProduct_mulVec_pos hn).ne'
  suffices hz : qfim A x *ᵥ c = 0 by rw [hz, dotProduct_zero]
  by_cases h : (A x).IsHermitian
  · let v := fun k => WithLp.ofLp (h.eigenvectorBasis k)
    have he (k l : n) :
        (∑ j, c j • (star (v l) ⬝ᵥ (pderiv A x j *ᵥ v k))) = 0 := by
      have heq := congrArg (fun M => star (v l) ⬝ᵥ (M *ᵥ v k)) hc
      simpa only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
        zero_mulVec, dotProduct_zero] using heq
    ext i
    rw [qfim, dif_pos h, mulVec, dotProduct]
    simp only [of_apply, Pi.zero_apply,
      mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hs : 0 < h.eigenvalues k + h.eigenvalues l
    · simp only [if_pos hs, div_mul_eq_mul_div, ← Finset.sum_div]
      refine div_eq_zero_iff.mpr (Or.inl ?_)
      have hz := congrArg (fun z => ((star (v k) ⬝ᵥ (pderiv A x i *ᵥ v l)) * z).re) (he k l)
      simp only [Finset.mul_sum, mul_smul_comm, Complex.re_sum, Complex.smul_re,
        smul_eq_mul, mul_zero, Complex.zero_re] at hz
      simpa only [v, mul_comm] using hz
    · simp [hs]
  · simp [qfim, h]

end ZhouQfi

open PurifMetrology Matrix

/-- The environment is orthonormal in a neighborhood. Only at the chosen
point do we require the derivative and basis identities. -/
structure ZhouAt {r : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (r ^ 2 - 1))))
    (f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ))
    (H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ)
    (φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))) : Prop where
  isOpen : IsOpen Ω
  orthonormal : ∀ ψ ∈ Ω, ∀ j l, star (f j ψ) ⬝ᵥ f l ψ = if j = l then 1 else 0
  deriv_eq : ∀ i j a,
    HasLineDerivAt ℝ (fun φ' => f j φ' a) ((-Complex.I • (H i φ *ᵥ f j φ)) a) φ
      (EuclideanSpace.single i 1)
  traceless : ∀ i, (H i φ).trace = 0
  linearIndependent : LinearIndependent ℝ (fun i => H i φ)

namespace ZhouDer
open Matrix PurifMetrology Filter
open scoped Topology

variable {m d r : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {Ω : Set (EuclideanSpace ℝ (Fin (r ^ 2 - 1)))}
    {f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ)}
    {H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ}
    {θ : EuclideanSpace ℝ (Fin m)} {φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))}

/-- Environmental orthonormality makes the matrix with columns `f` unitary. -/
noncomputable def U
    {ψ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))} (hE : ZhouAt Ω f H ψ) (hφ : φ ∈ Ω) : Matrix.unitaryGroup (Fin r) ℂ :=
  ⟨Matrix.of fun a j => f j φ a, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j : 1
    rw [Matrix.one_apply]
    exact hE.orthonormal φ hφ i j⟩

lemma U_apply
    {ψ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))} (hE : ZhouAt Ω f H ψ) (hφ : φ ∈ Ω) (a j : Fin r) :
    (U hE hφ).val a j = f j φ a := rfl

lemma herm (hrd : r ≤ d) :
    (purFamily hrd lam e f (joinParam θ φ)).IsHermitian := by
  simp only [purFamily, proj, IsHermitian, conjTranspose_vecMulVec, star_star]

lemma idemp (hrd : r ≤ d) (hS : SpectralOn Θ ρ r lam e)
    {ψ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))} (hE : ZhouAt Ω f H ψ)
    (hθ : θ ∈ Θ) (hφ : φ ∈ Ω) :
    purFamily hrd lam e f (joinParam θ φ) * purFamily hrd lam e f (joinParam θ φ) =
      purFamily hrd lam e f (joinParam θ φ) := by
  have hn := ZhouTrace.norm hrd hS hθ (U hE hφ)
  change star (purVec hrd lam e f θ φ) ⬝ᵥ purVec hrd lam e f θ φ = 1 at hn
  change proj (purVec hrd lam e f θ φ) * proj (purVec hrd lam e f θ φ) = _
  unfold proj
  rw [vecMulVec_mul_vecMulVec, hn, one_smul]
  rfl

section Lines
variable {k : ℕ}
lemma inr_line (θ : EuclideanSpace ℝ (Fin m)) (φ : EuclideanSpace ℝ (Fin k))
    (i : Fin k) (t : ℝ) :
    joinParam θ φ + t • EuclideanSpace.single (Sum.inr i) 1 =
      joinParam θ (φ + t • EuclideanSpace.single i 1) := by
  ext j
  cases j <;> simp [joinParam, Pi.single_apply]

lemma inl_line (θ : EuclideanSpace ℝ (Fin m)) (φ : EuclideanSpace ℝ (Fin k))
    (i : Fin m) (t : ℝ) :
    joinParam θ φ + t • EuclideanSpace.single (Sum.inl i) 1 =
      joinParam (θ + t • EuclideanSpace.single i 1) φ := by
  ext j
  cases j <;> simp [joinParam, Pi.single_apply]
end Lines

/-- Joint state vector in the parameter space with system and environment coordinates. -/
noncomputable def V (hrd : r ≤ d)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ))
    (z : EuclideanSpace ℝ (Fin m ⊕ Fin (r ^ 2 - 1))) :=
  purVec hrd lam e f (thetaPart z) (phiPart z)

lemma d_inr (hrd : r ≤ d) (hE : ZhouAt Ω f H φ) (_hφ : φ ∈ Ω)
    (θ : EuclideanSpace ℝ (Fin m)) (i : Fin (r ^ 2 - 1)) (a : Fin d × Fin r) :
    HasLineDerivAt ℝ (fun z => V hrd lam e f z a)
      (purVec hrd lam e (fun j t => -Complex.I • (H i t *ᵥ f j t)) θ φ a)
      (joinParam θ φ) (EuclideanSpace.single (Sum.inr i) 1) := by
  simp only [HasLineDerivAt, inr_line]
  change HasDerivAt (fun t : ℝ =>
    purVec hrd lam e f θ (φ + t • EuclideanSpace.single i 1) a) _ 0
  unfold purVec
  apply HasDerivAt.fun_sum
  intro j _
  exact HasDerivAt.const_mul _ (hE.deriv_eq i j a.2)

lemma d_proj {ι n : Type*} [Fintype ι] [DecidableEq ι]
    {v : EuclideanSpace ℝ ι → n → ℂ} {w : n → ℂ} {z : EuclideanSpace ℝ ι} {i : ι}
    (hd : ∀ a, HasLineDerivAt ℝ (fun x => v x a) (w a) z (EuclideanSpace.single i 1))
    (a b : n) :
    HasLineDerivAt ℝ (fun x => proj (v x) a b)
      ((vecMulVec w (star (v z)) + vecMulVec (v z) (star w)) a b)
      z (EuclideanSpace.single i 1) := by
  unfold HasLineDerivAt at *
  simpa only [zero_smul, add_zero] using! (hd a).fun_mul (hd b).star

lemma pderiv_inr (hrd : r ≤ d) (hE : ZhouAt Ω f H φ) (hφ : φ ∈ Ω)
    (θ : EuclideanSpace ℝ (Fin m)) (i : Fin (r ^ 2 - 1)) :
    pderiv (purFamily hrd lam e f) (joinParam θ φ) (Sum.inr i) =
      vecMulVec (purVec hrd lam e (fun j t => -Complex.I • (H i t *ᵥ f j t)) θ φ)
        (star (purVec hrd lam e f θ φ)) +
      vecMulVec (purVec hrd lam e f θ φ)
        (star (purVec hrd lam e (fun j t => -Complex.I • (H i t *ᵥ f j t)) θ φ)) := by
  ext a b : 1
  exact (d_proj (d_inr (lam := lam) (e := e) hrd hE hφ θ i) a b).lineDeriv


lemma d_V (hrd : r ≤ d) (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    (hE : ZhouAt Ω f H φ) (hθ : θ ∈ Θ) (hφ : φ ∈ Ω)
    (i : Fin m ⊕ Fin (r ^ 2 - 1)) (a : Fin d × Fin r) :
    HasLineDerivAt ℝ (fun z => V hrd lam e f z a)
      (pderivVec (V hrd lam e f) (joinParam θ φ) i a) (joinParam θ φ)
      (EuclideanSpace.single i 1) := by
  refine LineDifferentiableAt.hasLineDerivAt ?_
  cases i with
  | inr i => exact (d_inr hrd hE hφ θ i a).lineDifferentiableAt
  | inl i =>
    simp only [LineDifferentiableAt, inl_line]
    have hd : DifferentiableAt ℝ (fun y => purVec hrd lam e f y φ a) θ := by
      unfold purVec
      apply DifferentiableAt.fun_sum
      intro j _
      let k := Fin.castLE hrd j
      have hl := ((hS.smooth_lam k).contDiffAt (hΘo.mem_nhds hθ)).differentiableAt (by norm_num)
      have he := ((hS.smooth_e k a.1).contDiffAt (hΘo.mem_nhds hθ)).differentiableAt (by norm_num)
      exact ((Complex.ofRealCLM.differentiableAt.comp θ
        (hl.sqrt (hS.pos _ hθ k j.isLt).ne')).mul he).mul_const _
    exact (hd.lineDifferentiableAt (v := EuclideanSpace.single i 1))

lemma d_purFamily (hrd : r ≤ d) (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    (hE : ZhouAt Ω f H φ) (hθ : θ ∈ Θ) (hφ : φ ∈ Ω)
    (i : Fin m ⊕ Fin (r ^ 2 - 1)) (a b : Fin d × Fin r) :
    HasLineDerivAt ℝ (fun z => purFamily hrd lam e f z a b)
      (pderiv (purFamily hrd lam e f) (joinParam θ φ) i a b)
      (joinParam θ φ) (EuclideanSpace.single i 1) :=
  (d_proj (d_V hrd hΘo hS hE hθ hφ i) a b).lineDifferentiableAt.hasLineDerivAt

lemma pderiv_eq (hrd : r ≤ d) (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    (hE : ZhouAt Ω f H φ) (hθ : θ ∈ Θ) (hφ : φ ∈ Ω)
    (i : Fin m ⊕ Fin (r ^ 2 - 1)) :
    pderiv (purFamily hrd lam e f) (joinParam θ φ) i =
      vecMulVec (pderivVec (V hrd lam e f) (joinParam θ φ) i)
        (star (purVec hrd lam e f θ φ)) +
      vecMulVec (purVec hrd lam e f θ φ)
        (star (pderivVec (V hrd lam e f) (joinParam θ φ) i)) := by
  ext a b : 1
  exact (d_proj (d_V hrd hΘo hS hE hθ hφ i) a b).lineDeriv

lemma hermD (hrd : r ≤ d) (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    (hE : ZhouAt Ω f H φ) (hθ : θ ∈ Θ) (hφ : φ ∈ Ω)
    (i : Fin m ⊕ Fin (r ^ 2 - 1)) :
    (pderiv (purFamily hrd lam e f) (joinParam θ φ) i).IsHermitian := by
  rw [pderiv_eq hrd hΘo hS hE hθ hφ i]
  simp only [IsHermitian, conjTranspose_add, conjTranspose_vecMulVec, star_star, add_comm]

/-- Differentiate the projection identity entrywise. The identity need only hold
locally on the line itself, so joint differentiability is unnecessary. -/
lemma diff_idempotent {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    {P : EuclideanSpace ℝ ι → Matrix n n ℂ} {z : EuclideanSpace ℝ ι} {i : ι}
    (hd : ∀ a b, HasLineDerivAt ℝ (fun x => P x a b)
      (pderiv P z i a b) z (EuclideanSpace.single i 1))
    (hp : ∀ᶠ t : ℝ in 𝓝 0, P (z + t • EuclideanSpace.single i 1) *
      P (z + t • EuclideanSpace.single i 1) = P (z + t • EuclideanSpace.single i 1)) :
    pderiv P z i * P z + P z * pderiv P z i = pderiv P z i := by
  unfold HasLineDerivAt at hd
  ext a b : 1
  have hmul : HasDerivAt (fun t : ℝ => (P (z + t • EuclideanSpace.single i 1) *
      P (z + t • EuclideanSpace.single i 1)) a b)
      ((pderiv P z i * P z + P z * pderiv P z i) a b) 0 := by
    simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    apply HasDerivAt.fun_sum
    intro j _
    simpa only [zero_smul, add_zero] using (hd a j).fun_mul (hd j b)
  apply hmul.unique
  apply (hd a b).congr_of_eventuallyEq
  filter_upwards [hp] with t ht
  exact congrArg (fun M => M a b) ht

lemma idempD (hrd : r ≤ d) (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    (hE : ZhouAt Ω f H φ) (hθ : θ ∈ Θ) (hφ : φ ∈ Ω)
    (i : Fin m ⊕ Fin (r ^ 2 - 1)) :
    pderiv (purFamily hrd lam e f) (joinParam θ φ) i * purFamily hrd lam e f (joinParam θ φ) +
      purFamily hrd lam e f (joinParam θ φ) * pderiv (purFamily hrd lam e f) (joinParam θ φ) i =
      pderiv (purFamily hrd lam e f) (joinParam θ φ) i := by
  apply diff_idempotent (d_purFamily hrd hΘo hS hE hθ hφ i)
  cases i with
  | inl j =>
    have ho : ∀ᶠ t : ℝ in 𝓝 0, θ + t • EuclideanSpace.single j 1 ∈ Θ :=
      (show Continuous (fun t : ℝ => θ + t • EuclideanSpace.single j 1) by fun_prop).continuousAt
        (hΘo.mem_nhds (by simpa using hθ))
    filter_upwards [ho] with t ht
    rw [inl_line]
    exact idemp hrd hS hE ht hφ
  | inr j =>
    have ho : ∀ᶠ t : ℝ in 𝓝 0, φ + t • EuclideanSpace.single j 1 ∈ Ω :=
      (show Continuous (fun t : ℝ => φ + t • EuclideanSpace.single j 1) by fun_prop).continuousAt
        (hE.isOpen.mem_nhds (by simpa using hφ))
    filter_upwards [ho] with t ht
    rw [inr_line]
    exact idemp hrd hS hE hθ ht

end ZhouDer

namespace ZhouEnv
open Matrix PurifMetrology

variable {m d r : ℕ}
variable {S : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {θ : EuclideanSpace ℝ (Fin m)}
    {Ω : Set (EuclideanSpace ℝ (Fin (r ^ 2 - 1)))}
    {f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ)}
    {H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ}
    {φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))}

lemma outer_times {n : Type*} [Fintype n] (u v w : n → ℂ) :
    vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [vecMulVec_mulVec]
  funext j
  exact mul_comm _ _

/-- A real linear combination of vector variations which kills the projector
is parallel to the original normalized vector. -/
lemma parallel {n ι : Type*} [Fintype n] [Fintype ι] (v : n → ℂ)
    (hn : star v ⬝ᵥ v = 1) (w : ι → n → ℂ) (c : ι → ℝ)
    (h : (∑ i, c i • (vecMulVec (w i) (star v) + vecMulVec v (star (w i)))) = 0) :
    ∃ z : ℂ, (∑ i, c i • w i) = z • v := by
  have he := congrArg (fun M => M *ᵥ v) h
  simp only [sum_mulVec, smul_mulVec, add_mulVec, outer_times, hn, one_smul,
    smul_add, Finset.sum_add_distrib, zero_mulVec] at he
  refine ⟨-(∑ i, c i • (star (w i) ⬝ᵥ v)), ?_⟩
  rw [neg_smul, Finset.sum_smul]
  simp_rw [smul_assoc]
  exact eq_neg_of_add_eq_zero_left he

lemma recover_scalar (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    {U V : Matrix (Fin r) (Fin r) ℂ} {z : ℂ}
    (h : purU hrd lam e θ U = z • purU hrd lam e θ V) : U = z • V := by
  apply Matrix.ext
  intro a j
  have hpos := hS.pos θ hθ (Fin.castLE hrd j) j.isLt
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hpos).ne')
  rw [← ZhouTrace.recover hrd hS hθ U a j, h, Matrix.smul_apply, smul_eq_mul,
    mul_left_comm, ← ZhouTrace.recover hrd hS hθ V a j]
  simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  refine Fintype.sum_congr _ _ fun x => ?_
  ring

lemma columns_unitary (hE : ZhouAt Ω f H φ) (hφ : φ ∈ Ω) :
    (Matrix.of fun a j => f j φ a) ∈ Matrix.unitaryGroup (Fin r) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  apply Matrix.ext
  intro j k
  rw [Matrix.one_apply]
  exact hE.orthonormal φ hφ j k

lemma sum_variation (hrd : r ≤ d) (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (θ : EuclideanSpace ℝ (Fin m))
    (f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ))
    (H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ)
    (φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))) (c : Fin (r ^ 2 - 1) → ℝ) :
    (∑ i, c i • purVec hrd lam e (fun j x => -Complex.I • (H i x *ᵥ f j x)) θ φ) =
      purU hrd lam e θ ((-Complex.I • (∑ i, c i • H i φ)) * (Matrix.of fun a j => f j φ a)) := by
  funext p
  simp only [Matrix.smul_mul, Matrix.sum_mul]
  simp only [purVec, purU, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply, Pi.smul_apply,
    Finset.sum_apply, Complex.real_smul, smul_eq_mul, Finset.mul_sum, mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun j => ?_
  refine Fintype.sum_congr _ _ fun i => ?_
  refine Fintype.sum_congr _ _ fun a => ?_
  ring

lemma traceless_scalar {A : Matrix (Fin r) (Fin r) ℂ} (ht : A.trace = 0)
    {U : Matrix (Fin r) (Fin r) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin r) ℂ)
    {z : ℂ} (h : (-Complex.I • A) * U = z • U) : A = 0 := by
  by_cases hr : r = 0
  · subst r
    ext i
    exact Fin.elim0 i
  have he := congrArg (fun M => M * star U) h
  have hmul : U * star U = 1 := hU.2
  simp only [Matrix.mul_assoc, Matrix.smul_mul, hmul, Matrix.mul_one] at he
  have htr := congrArg Matrix.trace he
  rw [Matrix.trace_smul, ht, smul_zero, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul] at htr
  have hz := (mul_eq_zero.mp htr.symm).resolve_right (by exact_mod_cast hr)
  rw [hz, zero_smul] at he
  exact (smul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)

lemma inj_of_inr (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (hE : ZhouAt Ω f H φ) (hφ : φ ∈ Ω)
    (c : Fin (r ^ 2 - 1) → ℝ)
    (h : (∑ i, c i • (vecMulVec
        (purVec hrd lam e (fun j x => -Complex.I • (H i x *ᵥ f j x)) θ φ)
        (star (purVec hrd lam e f θ φ)) +
      vecMulVec (purVec hrd lam e f θ φ) (star
        (purVec hrd lam e (fun j x => -Complex.I • (H i x *ᵥ f j x)) θ φ)))) = 0) : c = 0 := by
  have hu := columns_unitary hE hφ
  have hn : star (purVec hrd lam e f θ φ) ⬝ᵥ purVec hrd lam e f θ φ = 1 :=
    ZhouTrace.norm hrd hS hθ ⟨_, hu⟩
  obtain ⟨z, hz⟩ := parallel _ hn
    (fun i => purVec hrd lam e (fun j x => -Complex.I • (H i x *ᵥ f j x)) θ φ) c h
  rw [sum_variation hrd lam e θ f H φ c] at hz
  have ht : (∑ i, c i • H i φ).trace = 0 := by
    simp [Matrix.trace_sum, Matrix.trace_smul, hE.traceless]
  have he := traceless_scalar ht hu (z := z) (recover_scalar hrd hS hθ hz)
  exact funext (Fintype.linearIndependent_iff.mp (hE.linearIndependent) c he)

/-- The traceless environmental generators have independent projector derivatives. -/
theorem injective (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hθ : θ ∈ S)
    (hE : ZhouAt Ω f H φ) (hφ : φ ∈ Ω) (c : Fin (r ^ 2 - 1) → ℝ)
    (h : (∑ i, c i • pderiv (purFamily hrd lam e f) (joinParam θ φ) (Sum.inr i)) = 0) :
    c = 0 := by
  apply inj_of_inr hrd hS hθ hE hφ c
  simp only [ZhouDer.pderiv_inr hrd hE hφ θ] at h
  exact h

end ZhouEnv

namespace ZhouMarginal
open Matrix PurifMetrology Topology Filter

variable {m d r : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    {Ω : Set (EuclideanSpace ℝ (Fin (r ^ 2 - 1)))}
    {f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ)}
    {H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ}
    {θ : EuclideanSpace ℝ (Fin m)}
    {φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))}

/-- The derivative of the reduced state in a coordinate of the joint model.
Only the system coordinates survive the partial trace. -/
theorem derivative (hrd : r ≤ d) (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    (hE : ZhouAt Ω f H φ) (hθ : θ ∈ Θ) (hφ : φ ∈ Ω)
    (hD : ∀ (i : Fin m ⊕ Fin (r ^ 2 - 1)) (a b : Fin d × Fin r),
      HasLineDerivAt ℝ (fun x => purFamily hrd lam e f x a b)
        (pderiv (purFamily hrd lam e f) (joinParam θ φ) i a b)
        (joinParam θ φ) (EuclideanSpace.single i 1))
    (i : Fin m ⊕ Fin (r ^ 2 - 1)) (a b : Fin d) :
    (∑ j, pderiv (purFamily hrd lam e f) (joinParam θ φ) i (a,j) (b,j)) =
      Sum.elim (fun k => pderiv ρ θ k a b) (fun _ => (0 : ℂ)) i := by
  let z (t : ℝ) := joinParam θ φ + t • EuclideanSpace.single i 1
  have hz : Tendsto z (𝓝 0) (𝓝 (joinParam θ φ)) := by
    simpa [z] using (show Continuous z by unfold z; fun_prop).tendsto 0
  have hsys : Tendsto (fun t => thetaPart (z t)) (𝓝 0) (𝓝 θ) := by
    have h : Continuous (thetaPart (m := m) (k := r ^ 2 - 1)) := by
      unfold thetaPart
      fun_prop
    exact (h.tendsto _).comp hz
  have henv : Tendsto (fun t => phiPart (z t)) (𝓝 0) (𝓝 φ) := by
    have h : Continuous (phiPart (m := m) (k := r ^ 2 - 1)) := by
      unfold phiPart
      fun_prop
    exact (h.tendsto _).comp hz
  have hsum : HasDerivAt (fun t => ∑ j, purFamily hrd lam e f (z t) (a,j) (b,j))
      (∑ j, pderiv (purFamily hrd lam e f) (joinParam θ φ) i (a,j) (b,j)) 0 :=
    HasDerivAt.fun_sum (fun j _ => hD i (a,j) (b,j))
  have heq : (fun t => ρ (thetaPart (z t)) a b) =ᶠ[𝓝 (0 : ℝ)]
      fun t => ∑ j, purFamily hrd lam e f (z t) (a,j) (b,j) := by
    filter_upwards [hsys.eventually (hΘo.eventually_mem hθ),
      henv.eventually (hE.isOpen.eventually_mem hφ)] with t ht hu
    let U : Matrix.unitaryGroup (Fin r) ℂ := ⟨Matrix.of (fun a j => f j (phiPart (z t)) a), by
      apply Matrix.mem_unitaryGroup_iff'.mpr
      ext j l : 1
      rw [Matrix.one_apply]
      exact hE.orthonormal _ hu j l⟩
    exact (ZhouTrace.partialTrace hrd hS ht U a b).symm
  refine (hsum.congr_of_eventuallyEq heq).deriv.symm.trans ?_
  dsimp only [z]
  cases i with
  | inl i =>
    have he (t : ℝ) :
        thetaPart (joinParam θ φ + t • EuclideanSpace.single (.inl i) 1) =
          θ + t • EuclideanSpace.single i 1 := by
      ext j
      simp [thetaPart, joinParam]
    simp only [he]
    rfl
  | inr i =>
    have he (t : ℝ) :
        thetaPart (joinParam θ φ + t • EuclideanSpace.single (.inr i) 1) = θ := by
      ext j
      simp [thetaPart, joinParam]
    simp only [he]
    exact (hasDerivAt_const (0 : ℝ) (ρ θ a b)).deriv

theorem mixed (hrd : r ≤ d) (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    (hE : ZhouAt Ω f H φ) (hθ : θ ∈ Θ) (hφ : φ ∈ Ω)
    (hD : ∀ (i : Fin m ⊕ Fin (r ^ 2 - 1)) (a b : Fin d × Fin r),
      HasLineDerivAt ℝ (fun x => purFamily hrd lam e f x a b)
        (pderiv (purFamily hrd lam e f) (joinParam θ φ) i a b)
        (joinParam θ φ) (EuclideanSpace.single i 1))
    (c : (Fin m ⊕ Fin (r ^ 2 - 1)) → ℝ)
    (hc : (∑ i, c i • pderiv (purFamily hrd lam e f) (joinParam θ φ) i) = 0) :
    (∑ i, c (.inl i) • pderiv ρ θ i) = 0 := by
  ext a b : 1
  have h := congrArg (fun A : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ =>
    ∑ j : Fin r, A (a,j) (b,j)) hc
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, Finset.sum_const_zero] at h
  rw [Finset.sum_comm] at h
  simp only [← Finset.smul_sum, derivative hrd hΘo hS hE hθ hφ hD] at h
  rw [Fintype.sum_sum_type] at h
  simpa [Matrix.sum_apply] using h

end ZhouMarginal

namespace ZhouPoint

/-- The reduced derivative kills the system coefficients first. The remaining
environmental coefficients vanish because a traceless scalar is zero. -/
theorem positive {m d r : ℕ} (hrd : r ≤ d)
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ}
    {lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ}
    {e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)}
    (hΘo : IsOpen Θ) (hS : SpectralOn Θ ρ r lam e)
    {Ω : Set (EuclideanSpace ℝ (Fin (r ^ 2 - 1)))}
    {f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ)}
    {H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ}
    {θ : EuclideanSpace ℝ (Fin m)} {φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))}
    (hE : ZhouAt Ω f H φ) (hθ : θ ∈ Θ) (hφ : φ ∈ Ω) (hp : (qfim ρ θ).PosDef) :
    (qfim (purFamily hrd lam e f) (joinParam θ φ)).PosDef := by
  apply ZhouQfi.posDef (ZhouDer.herm hrd) (ZhouDer.idempD hrd hΘo hS hE hθ hφ)
    (ZhouDer.hermD hrd hΘo hS hE hθ hφ)
  intro c hc
  have hleft := ZhouQfi.injective hp (fun i => c (.inl i))
    (ZhouMarginal.mixed hrd hΘo hS hE hθ hφ (ZhouDer.d_purFamily hrd hΘo hS hE hθ hφ) c hc)
  have hl (i) : c (.inl i) = 0 := congrFun hleft i
  rw [Fintype.sum_sum_type] at hc
  simp only [hl, zero_smul, Finset.sum_const_zero, zero_add] at hc
  have hr := ZhouEnv.injective hrd hS hθ hE hφ (fun i => c (.inr i)) hc
  funext i
  cases i with
  | inl j => exact hl j
  | inr j => exact congrFun hr j

end ZhouPoint

namespace ZhouSmooth
open Matrix PurifMetrology NormedSpace Filter
open scoped Topology Matrix.Norms.L2Operator
noncomputable section

variable {m d r : ℕ}
abbrev Param (r : ℕ) := EuclideanSpace ℝ (Fin (r ^ 2 - 1))
abbrev Sys (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Both (m r : ℕ) := EuclideanSpace ℝ (Fin m ⊕ Fin (r ^ 2 - 1))
abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℂ
abbrev Gen (r : ℕ) := Fin (r ^ 2 - 1) → Mat r

variable {S : Set (Sys m)}
    {ρ : Sys m → Mat d}
    {lam : Fin d → Sys m → ℝ}
    {e : Fin d → Sys m → (Fin d → ℂ)}
    {θ : Sys m}
    {H : Gen r}

lemma unitaryExp (hH : IsTracelessHermitianBasis H) (φ : Param r) :
    expChart H φ ∈ Matrix.unitaryGroup (Fin r) ℂ := by
  let X := -Complex.I • ∑ i, (φ i : ℂ) • H i
  have hX : star X = -X := by
    have hb (i) := (hH.1 i).eq
    rw [Matrix.star_eq_conjTranspose]
    simp [X, Matrix.conjTranspose_sum, hb]
  change exp X ∈ unitary (Mat r)
  rw [Unitary.mem_iff, star_exp, hX, ← Matrix.exp_add_of_commute _ _
    (Commute.refl X).neg_left, ← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right]
  simp

lemma hermitian (hrd : r ≤ d) (lam : Fin d → Sys m → ℝ)
    (e : Fin d → Sys m → (Fin d → ℂ))
    (H : Gen r) (U : Matrix.unitaryGroup (Fin r) ℂ) (θ : Sys m) :
    (purCFamily hrd lam e H U (joinParam θ 0)).IsHermitian := by
  simp only [purCFamily, proj, IsHermitian, conjTranspose_vecMulVec, star_star]

lemma idem (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hH : IsTracelessHermitianBasis H)
    (U : Matrix.unitaryGroup (Fin r) ℂ) {x : Both m r} (hx : thetaPart x ∈ S) :
    purCFamily hrd lam e H U x * purCFamily hrd lam e H U x =
      purCFamily hrd lam e H U x := by
  let V : Matrix.unitaryGroup (Fin r) ℂ := ⟨expChart H (phiPart x), unitaryExp hH _⟩
  have hn := ZhouTrace.norm hrd hS hx (V * U)
  change star (purC hrd lam e H U (thetaPart x) (phiPart x)) ⬝ᵥ
    purC hrd lam e H U (thetaPart x) (phiPart x) = 1 at hn
  simp only [purCFamily, proj, Matrix.vecMulVec_mul_vecMulVec, hn, one_smul]

lemma ctTheta : ContDiff ℝ 1 (thetaPart : Both m r → Sys m) := by
  apply (contDiff_piLp 2).mpr
  intro j
  exact (EuclideanSpace.proj (Sum.inl j) : Both m r →L[ℝ] ℝ).contDiff

lemma ctPhi : ContDiff ℝ 1 (phiPart : Both m r → Param r) := by
  apply (contDiff_piLp 2).mpr
  intro j
  exact (EuclideanSpace.proj (Sum.inr j) : Both m r →L[ℝ] ℝ).contDiff

lemma ctJoin : ContDiff ℝ 1 (fun θ : Sys m => (joinParam θ (0 : Param r))) := by
  apply (contDiff_piLp 2).mpr
  rintro (j|j)
  · exact (EuclideanSpace.proj j : Sys m →L[ℝ] ℝ).contDiff
  · exact contDiff_const

lemma ctChart (H : Gen r) : ContDiff ℝ 1 (expChart H) := by
  have expC : ContDiff ℝ 1 (exp : Mat r → Mat r) :=
    contDiff_iff_contDiffAt.mpr fun x => (exp_analytic x).contDiffAt
  unfold expChart
  apply expC.comp
  apply ContDiff.const_smul
  apply ContDiff.sum
  intro i _
  exact (Complex.ofRealCLM.contDiff.comp
    (EuclideanSpace.proj i : Param r →L[ℝ] ℝ).contDiff).smul contDiff_const

set_option maxHeartbeats 800000 in
lemma ctPur (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hSo : IsOpen S)
    (H : Gen r) (z : Both m r × Mat r) (hz : thetaPart z.1 ∈ S) (a : Fin d × Fin r) :
    ContDiffAt ℝ 1 (fun p : Both m r × Mat r =>
      purC hrd lam e H p.2 (thetaPart p.1) (phiPart p.1) a) z := by
  have cθ : ContDiff ℝ 1 (fun p : Both m r × Mat r => thetaPart p.1) :=
    ctTheta.comp contDiff_fst
  have cφ : ContDiff ℝ 1 (fun p : Both m r × Mat r => phiPart p.1) :=
    ctPhi.comp contDiff_fst
  have cM : ContDiff ℝ 1 (fun p : Both m r × Mat r => expChart H (phiPart p.1) * p.2) :=
    ((ctChart H).comp cφ).mul contDiff_snd
  unfold purC purU
  apply ContDiffAt.sum
  intro j _
  let k := Fin.castLE hrd j
  have cl : ContDiffAt ℝ 1 (lam k) (thetaPart z.1) :=
    ((hS.smooth_lam k).contDiffAt (hSo.mem_nhds hz)).of_le (by norm_num)
  have ce : ContDiffAt ℝ 1 (fun θ => e k θ a.1) (thetaPart z.1) :=
    ((hS.smooth_e k a.1).contDiffAt (hSo.mem_nhds hz)).of_le (by norm_num)
  have csq := (cl.sqrt (hS.pos _ hz k j.isLt).ne').comp z cθ.contDiffAt
  have cM' := (Matrix.entryLinearMap ℝ ℂ a.2 j).toContinuousLinearMap.contDiff.comp cM
  exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp z csq).mul
    (ce.comp z cθ.contDiffAt)).mul cM'.contDiffAt

lemma ctFamily (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hSo : IsOpen S)
    (H : Gen r) (z : Both m r × Mat r) (hz : thetaPart z.1 ∈ S) (a b : Fin d × Fin r) :
    ContDiffAt ℝ 1 (fun p : Both m r × Mat r =>
      purCFamily hrd lam e H p.2 p.1 a b) z := by
  exact (ctPur hrd hS hSo H z hz a).mul
    (Complex.conjCLE.contDiff.contDiffAt.comp z (ctPur hrd hS hSo H z hz b))


lemma fixedLine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E × F → ℂ) (x : E) (U : F)
    (h : ContDiffAt ℝ 1 g (x,U)) (v : E) :
    lineDeriv ℝ (fun y => g (y,U)) x v = fderiv ℝ g (x,U) (v,0) := by
  apply HasLineDerivAt.lineDeriv
  have hd := (h.differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt (v,0)
  simpa [HasLineDerivAt, Prod.mk_add_mk] using hd

set_option maxHeartbeats 800000 in
lemma cont (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hSo : IsOpen S)
    (H : Gen r) (i : Fin m ⊕ Fin (r ^ 2 - 1)) :
    ContinuousOn (fun p : Sys m × Matrix.unitaryGroup (Fin r) ℂ =>
      pderiv (purCFamily hrd lam e H p.2) (joinParam p.1 0) i) (S ×ˢ Set.univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_matrix
  intro a b
  let f : Both m r × Mat r → ℂ := fun p => purCFamily hrd lam e H p.2 p.1 a b
  let T := ↥(S ×ˢ (Set.univ : Set (Matrix.unitaryGroup (Fin r) ℂ)))
  let j : T → Both m r × Mat r := fun p => (joinParam p.val.1 0, p.val.2.val)
  have cj : Continuous j :=
    (ctJoin.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  have hf (p : T) : ContDiffAt ℝ 1 f (j p) :=
    ctFamily hrd hS hSo H (j p) p.property.1 a b
  let v : Both m r := EuclideanSpace.single i 1
  change Continuous (fun p : T => lineDeriv ℝ (fun y => f (y,(j p).2)) (j p).1 v)
  have heq (p : T) : lineDeriv ℝ (fun y => f (y,(j p).2)) (j p).1 v =
      fderiv ℝ f (j p) (v,0) := fixedLine f _ _ (hf p) v
  simp_rw [heq]
  rw [continuous_iff_continuousAt]
  intro p
  exact ((hf p).continuousAt_fderiv one_ne_zero |>.comp cj.continuousAt).clm_apply
    continuousAt_const

/-- Every parameter derivative of the purification is tangent to the projector locus. -/
lemma deriv (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hSo : IsOpen S)
    (hH : IsTracelessHermitianBasis H) (U : Matrix.unitaryGroup (Fin r) ℂ)
    (hθ : θ ∈ S) (i : Fin m ⊕ Fin (r ^ 2 - 1)) :
    let A := purCFamily hrd lam e H U
    let x := joinParam θ (0 : Param r)
    pderiv A x i * A x + A x * pderiv A x i = pderiv A x i := by
  let x := joinParam θ (0 : Param r)
  apply ZhouQfi.idem_deriv
  · have hx : thetaPart x ∈ S := hθ
    have he : ∀ᶠ y in 𝓝 x, thetaPart y ∈ S := ctTheta.continuous.continuousAt
      (hSo.mem_nhds hx)
    filter_upwards [he] with y hy using idem hrd hS hH U hy
  intro a b
  have hf := ctFamily hrd hS hSo H (x,U.val) hθ a b
  have hj : DifferentiableAt ℝ (fun y => (y,U.val)) x :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  exact (hf.differentiableAt one_ne_zero).comp x hj

end
end ZhouSmooth

namespace ZhouZero
open Matrix PurifMetrology NormedSpace
open scoped Matrix.Norms.L2Operator

variable {r : ℕ}

noncomputable def col (H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ)
    (U : Matrix.unitaryGroup (Fin r) ℂ) (j : Fin r)
    (φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))) (a : Fin r) : ℂ :=
  (expChart H φ * U.val) a j

lemma orthonormal {H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ}
    (hH : IsTracelessHermitianBasis H) (U : Matrix.unitaryGroup (Fin r) ℂ)
    (φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))) (j l : Fin r) :
    star (col H U j φ) ⬝ᵥ col H U l φ = if j = l then 1 else 0 := by
  let V : Matrix.unitaryGroup (Fin r) ℂ := ⟨expChart H φ, ZhouSmooth.unitaryExp hH φ⟩
  have he := congrArg (fun A : Matrix (Fin r) (Fin r) ℂ => A j l)
    (Matrix.UnitaryGroup.star_mul_self (V * U))
  rw [Matrix.one_apply] at he
  exact he

lemma chart_deriv (H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ)
    (i : Fin (r ^ 2 - 1)) :
    HasLineDerivAt ℝ (expChart H) (-Complex.I • H i) 0 (EuclideanSpace.single i 1) := by
  have h (t : ℝ) :
      expChart H (0 + t • EuclideanSpace.single i 1) = exp (t • (-Complex.I • H i)) := by
    unfold expChart
    simp [PiLp.single_apply, ite_smul, smul_comm t]
  unfold HasLineDerivAt
  simp_rw [h]
  simpa only [zero_smul, exp_zero, Matrix.one_mul] using
    hasDerivAt_exp_smul_const (-Complex.I • H i) (0 : ℝ)

lemma deriv (H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ)
    (U : Matrix.unitaryGroup (Fin r) ℂ) (i : Fin (r ^ 2 - 1)) (j a : Fin r) :
    HasLineDerivAt ℝ (fun φ => col H U j φ a) ((-Complex.I • (H i *ᵥ col H U j 0)) a)
      0 (EuclideanSpace.single i 1) := by
  have hd := chart_deriv H i
  unfold HasLineDerivAt at hd
  have hd' := (Matrix.entryLinearMap ℝ ℂ a j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) (hd.mul_const U.val)
  have hc : col H U j 0 = fun b => U.val b j := by
    funext b
    simp [col, expChart]
  rw [hc]
  rw [Matrix.smul_mul] at hd'
  exact hd'

end ZhouZero

namespace ZhouPos
open PurifMetrology Matrix
theorem center {m d r : ℕ} (hrd : r ≤ d)
    (Θ Θd : Set (EuclideanSpace ℝ (Fin m)))
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (hA : AppendixA_Thm2 Θ Θd ρ r lam e)
    (H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ) (hH : IsTracelessHermitianBasis H) :
    ∀ U : Matrix.unitaryGroup (Fin r) ℂ, ∀ θ ∈ closure Θ,
      (qfim (purCFamily hrd lam e H U) (joinParam θ 0)).PosDef := by
  intro U θ hθ
  have h : ZhouAt Set.univ (ZhouZero.col H U) (fun i _ => H i) 0 :=
    ⟨isOpen_univ, fun φ _ => ZhouZero.orthonormal hH U φ, ZhouZero.deriv H U, hH.2.1, hH.2.2⟩
  have ht := hA.closure_subset hθ
  have heq : purCFamily hrd lam e H U = purFamily hrd lam e (ZhouZero.col H U) := by
    rfl
  rw [heq]
  exact ZhouPoint.positive hrd hA.isOpen_ext hA.regular.spectral h ht
    (Set.mem_univ _) (hA.regular.qfim_posDef θ ht)
end ZhouPos

namespace ZhouDist
open Matrix PurifMetrology
open scoped Matrix.Norms.L2Operator
variable {n : Type} [Fintype n]

theorem phase {u v : n → ℂ} (h : PhaseEq u v) : proj u = proj v := by
  obtain ⟨α, rfl⟩ := h
  unfold proj
  rw [star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul]
  simp [Complex.mul_conj', Complex.norm_exp_ofReal_mul_I]

theorem idemp (u : n → ℂ) (hu : star u ⬝ᵥ u = 1) : proj u * proj u = proj u := by
  unfold proj
  rw [vecMulVec_mul_vecMulVec, hu, one_smul]

omit [Fintype n] in
theorem selfadj (u : n → ℂ) : IsSelfAdjoint (proj u) := by
  unfold IsSelfAdjoint proj
  rw [Matrix.star_eq_conjTranspose, conjTranspose_vecMulVec, star_star]

theorem sandwich (u v : n → ℂ) :
    proj u * proj v * proj u = ((‖star u ⬝ᵥ v‖ : ℂ) ^ 2) • proj u := by
  unfold proj
  rw [vecMulVec_mul_vecMulVec, vecMulVec_smul, Matrix.smul_mul,
    vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul, Matrix.star_dotProduct v u,
    Complex.star_def, Complex.mul_conj']

theorem unit_norm (u : n → ℂ) (hu : star u ⬝ᵥ u = 1) : ‖WithLp.toLp 2 u‖ = 1 := by
  have h : ‖WithLp.toLp 2 u‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change Complex.re (star u ⬝ᵥ u) = 1
    rw [hu, Complex.one_re]
  nlinarith [norm_nonneg (WithLp.toLp 2 u)]

theorem nonneg (u v : n → ℂ) (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) :
    0 ≤ infidelity u v := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, unit_norm u hu, unit_norm v hv,
    one_mul] at h
  change ‖star u ⬝ᵥ v‖ ≤ 1 at h
  unfold infidelity
  nlinarith [norm_nonneg (star u ⬝ᵥ v)]

/-- For two rank-one orthogonal projections the difference satisfies a cubic
identity with coefficient the infidelity. -/
theorem cubic (u v : n → ℂ) (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) :
    (proj u - proj v) * (proj u - proj v) * (proj u - proj v) =
      (infidelity u v : ℂ) • (proj u - proj v) := by
  have hswap : ‖star v ⬝ᵥ u‖ = ‖star u ⬝ᵥ v‖ := by
    rw [Matrix.star_dotProduct v u, norm_star]
  have hp := idemp u hu
  have hq := idemp v hv
  have hpq : proj u * proj v * proj v = proj u * proj v := by rw [mul_assoc, hq]
  have hqp : proj v * proj u * proj u = proj v * proj u := by rw [mul_assoc, hp]
  simp only [sub_mul, mul_sub, hp, hq, hpq, hqp, sandwich, hswap]
  unfold infidelity
  rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, sub_smul, one_smul, smul_sub]
  abel

variable [DecidableEq n]

/-- Taking the norm of the fourth power and using the C⋆-identity twice
identifies the operator norm squared exactly. -/
theorem norm_sq (u v : n → ℂ) (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) :
    ‖proj u - proj v‖ ^ 2 = infidelity u v := by
  by_cases h : proj u = proj v
  · have hP : (proj u).trace = 1 := by
      rw [proj, trace_vecMulVec, dotProduct_comm, hu]
    have he := sandwich u v
    rw [← h, idemp u hu, idemp u hu] at he
    have hc := congrArg Matrix.trace he
    rw [trace_smul, hP, smul_eq_mul, mul_one, ← Complex.ofReal_pow] at hc
    have hn : ‖star u ⬝ᵥ v‖ ^ 2 = 1 := Complex.ofReal_injective (hc.symm.trans Complex.ofReal_one.symm)
    rw [h, sub_self, norm_zero, infidelity, hn]
    norm_num
  · let A := proj u - proj v
    have ha : IsSelfAdjoint A := (selfadj u).sub (selfadj v)
    have haa : IsSelfAdjoint (A * A) := by rw [← sq]; exact ha.pow 2
    have hn : ‖A * A‖ ≠ 0 := by
      rw [ha.norm_mul_self]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
    have h4 : A * A * (A * A) = (infidelity u v : ℂ) • (A * A) := by
      rw [← mul_assoc, ← Matrix.smul_mul, cubic u v hu hv]
    have he := congrArg (fun B : Matrix n n ℂ => ‖B‖) h4
    change ‖A * A * (A * A)‖ = ‖(infidelity u v : ℂ) • (A * A)‖ at he
    rw [haa.norm_mul_self, sq, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (nonneg u v hu hv)] at he
    have hh := mul_right_cancel₀ hn he
    rw [ha.norm_mul_self] at hh
    exact hh

theorem dist (u v : n → ℂ) (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (η : ℝ) (h : infidelity u v < η) :
    ‖proj u - proj v‖ ≤ Real.sqrt η :=
  Real.le_sqrt_of_sq_le ((norm_sq u v hu hv).le.trans h.le)

end ZhouDist

namespace ZhouImm
open Matrix PurifMetrology ZhouSmooth
open scoped Matrix.Norms.L2Operator

private theorem matrix_ct {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype n] [DecidableEq n] {A : E → Matrix n n ℂ} {p : E}
    (h : ∀ a b, ContDiffAt ℝ 1 (fun q => A q a b) p) : ContDiffAt ℝ 1 A p := by
  have he : A = fun q => ∑ a : n, ∑ b : n, Matrix.single a b (A q a b) :=
    funext fun q => Matrix.matrix_eq_sum_single (A q)
  rw [he]
  apply ContDiffAt.sum
  intro a _
  apply ContDiffAt.sum
  intro b _
  exact (Matrix.singleLinearMap (α := ℂ) ℝ a b).toContinuousLinearMap.contDiff.contDiffAt.comp p
    (h a b)

/-- The center coordinate is carried along unchanged, so a tangent in
the kernel must have zero center component. The QFIM controls the rest. -/
private theorem immersion {ι n E : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
    [DecidableEq n] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : EuclideanSpace ℝ ι × E → Matrix n n ℂ) (x : EuclideanSpace ℝ ι) (U : E)
    (h : ContDiffAt ℝ 1 A (x,U)) (hp : (qfim (fun y => A (y,U)) x).PosDef) :
    Function.Injective (fderiv ℝ (fun p => (A p, p.2)) (x,U)) := by
  let D := fderiv ℝ A (x,U)
  have hd : HasFDerivAt A D (x,U) := (h.differentiableAt one_ne_zero).hasFDerivAt
  have he (i : ι) : pderiv (fun y => A (y,U)) x i = D (EuclideanSpace.single i 1,0) := by
    ext a b : 1
    let L := (Matrix.entryLinearMap ℝ ℂ a b).toContinuousLinearMap
    let v := EuclideanSpace.single i (1 : ℝ)
    have hs := (L.hasFDerivAt.comp (x,U) hd).hasLineDerivAt (v,0)
    have heq : HasLineDerivAt ℝ (fun y => A (y,U) a b) (D (v,0) a b) x v := by
      change HasDerivAt (fun t : ℝ => A (x + t • v,U) a b) (D (v,0) a b) 0
      change HasDerivAt (fun t : ℝ => A ((x,U) + t • (v,(0 : E))) a b) (D (v,0) a b) 0 at hs
      simpa [Prod.mk_add_mk] using hs
    exact heq.lineDeriv
  rw [(hd.prodMk hasFDerivAt_snd).fderiv]
  have hz (v : EuclideanSpace ℝ ι) (hv : D (v,0) = 0) : v = 0 := by
    have hsum : (∑ i : ι, v i • (EuclideanSpace.single i (1 : ℝ), (0 : E))) = (v,0) := by
      apply Prod.ext
      · rw [Prod.fst_sum]
        ext j
        simp [WithLp.ofLp_sum, Pi.single_apply]
      · simp [Prod.snd_sum]
    have hw : WithLp.ofLp v = 0 := by
      apply ZhouQfi.injective hp
      simp only [he, ← map_smul, ← map_sum, hsum, hv]
    exact WithLp.ofLp_injective 2 hw
  rintro ⟨u,u'⟩ ⟨v,v'⟩ huv
  have hU : u' = v' := congrArg Prod.snd huv
  subst v'
  have hD : D (u,u') = D (v,u') := congrArg Prod.fst huv
  have hz' : D (u - v,0) = 0 := by
    have ha := sub_eq_zero.mpr hD
    rw [← map_sub] at ha
    simpa using ha
  rw [sub_eq_zero.mp (hz _ hz')]

variable {m d r : ℕ} {S : Set (Sys m)} {ρ : Sys m → Mat d}
    {lam : Fin d → Sys m → ℝ} {e : Fin d → Sys m → (Fin d → ℂ)}
    {θ : Sys m}

noncomputable def g (hrd : r ≤ d) (lam : Fin d → Sys m → ℝ)
    (e : Fin d → Sys m → (Fin d → ℂ)) (H : Gen r)
    (p : Both m r × Mat r) : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ × Mat r :=
  (purCFamily hrd lam e H p.2 p.1, p.2)

theorem ct (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hSo : IsOpen S)
    (H : Gen r) (U : Matrix.unitaryGroup (Fin r) ℂ) (hθ : θ ∈ S) :
    ContDiffAt ℝ 1 (g hrd lam e H) (joinParam θ 0,U.val) := by
  apply ContDiffAt.prodMk _ contDiffAt_snd
  exact matrix_ct (ctFamily hrd hS hSo H _ hθ)

theorem inj (hrd : r ≤ d) (hS : SpectralOn S ρ r lam e) (hSo : IsOpen S)
    (H : Gen r) (U : Matrix.unitaryGroup (Fin r) ℂ) (hθ : θ ∈ S)
    (hp : (qfim (purCFamily hrd lam e H U) (joinParam θ 0)).PosDef) :
    Function.Injective (fderiv ℝ (g hrd lam e H) (joinParam θ 0,U.val)) := by
  exact immersion (fun p : Both m r × Mat r => purCFamily hrd lam e H p.2 p.1)
    _ U.val (ct hrd hS hSo H U hθ).fst hp

end ZhouImm

namespace ZhouInversion
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} {g : E → F}

/-- An injective strict derivative gives a uniform lower bound on secants in some ball. -/
theorem localBound {x : E} (hg : ContDiffAt ℝ 1 g x)
    (hi : Function.Injective (fderiv ℝ g x)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ u ∈ Metric.ball x δ, ∀ v ∈ Metric.ball x δ,
      ‖v - u‖ ≤ C * ‖g v - g u‖ := by
  obtain ⟨M, hM, hL⟩ := (fderiv ℝ g x).toLinearMap.injective_iff_antilipschitz.mp hi
  have hd : HasStrictFDerivAt g (fderiv ℝ g x) x := hg.hasStrictFDerivAt one_ne_zero
  obtain ⟨s, hs, hlin⟩ := hd.approximates_deriv_on_nhds
    (Or.inr (show 0 < M⁻¹ / 2 by positivity))
  have hlt : M⁻¹ / 2 < M⁻¹ := NNReal.half_lt_self (by positivity)
  have hbound : AntilipschitzWith (M⁻¹ - M⁻¹ / 2)⁻¹ (s.domRestrict g) := by
    convert! (hL.domRestrict s).add_lipschitzWith hlin.lipschitz_sub hlt
    simp [Set.domRestrict]
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hs
  have hpos : 0 < M⁻¹ - M⁻¹ / 2 := tsub_pos_of_lt hlt
  refine ⟨δ, hδ, ((M⁻¹ - M⁻¹ / 2)⁻¹ : ℝ≥0), by positivity, ?_⟩
  intro u hu v hv
  simpa only [Subtype.dist_eq, Set.domRestrict_apply, dist_eq_norm] using
    hbound.le_mul_dist ⟨v, hsub hv⟩ ⟨u, hsub hu⟩

/-- One radius and one inverse Lipschitz constant work at every center in the compact set. -/
theorem inverse (hK : IsCompact K) (hg : ∀ x ∈ K, ContDiffAt ℝ 1 g x)
    (hi : ∀ x ∈ K, Function.Injective (fderiv ℝ g x)) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ y : E, ‖y - x‖ < κ →
      ‖y - x‖ ≤ C * ‖g y - g x‖ := by
  refine hK.induction_on (p := fun s => ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ x ∈ s, ∀ y : E, ‖y - x‖ < κ → ‖y - x‖ ≤ C * ‖g y - g x‖) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, 1, one_pos, by simp⟩
  · rintro s t hst ⟨κ, hκ, C, hC, hb⟩
    exact ⟨κ, hκ, C, hC, fun x hx => hb x (hst hx)⟩
  · rintro s t ⟨κ, hκ, C, hC, hb⟩ ⟨κ', hκ', C', hC', hb'⟩
    refine ⟨min κ κ', lt_min hκ hκ', max C C', lt_max_of_lt_left hC, ?_⟩
    rintro x (hx | hx) y hy
    · exact (hb x hx y (lt_min_iff.mp hy).1).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact (hb' x hx y (lt_min_iff.mp hy).2).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · intro x hx
    obtain ⟨δ, hδ, C, hC, hb⟩ := localBound (hg x hx) (hi x hx)
    have hhalf := half_pos hδ
    refine ⟨Metric.ball x (δ / 2), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hhalf),
      δ / 2, hhalf, C, hC, ?_⟩
    intro u hu v hv
    rw [Metric.mem_ball] at hu
    apply hb u (Metric.mem_ball.mpr (hu.trans (half_lt_self hδ))) v
    rw [Metric.mem_ball]
    rw [← dist_eq_norm] at hv
    linarith [dist_triangle v u x]

end ZhouInversion

namespace ZhouStability
open Matrix PurifMetrology ZhouSmooth
open scoped Matrix.Norms.L2Operator

private theorem norm_fixed {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (a b : E) (u : F) : ‖(a,u) - (b,u)‖ = ‖a - b‖ := by
  simp [Prod.norm_def]

private theorem join_zero_ct (m r : ℕ) :
    Continuous (fun x : Sys m => joinParam x (0 : Param r)) := by
  unfold joinParam
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  cases i <;> simp <;> fun_prop

/-- Carry the center unitary as an unchanged variable when applying the uniform
inverse estimate. S3 supplies the unique representative in that common radius. -/
theorem s6 {m d r : ℕ} (hrd : r ≤ d)
    (Θ Θd : Set (EuclideanSpace ℝ (Fin m)))
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (hA : AppendixA_Thm2 Θ Θd ρ r lam e)
    (H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ) (hH : IsTracelessHermitianBasis H)
    (hp : ∀ U : Matrix.unitaryGroup (Fin r) ℂ, ∀ θ ∈ closure Θ,
      (qfim (purCFamily hrd lam e H U) (joinParam θ 0)).PosDef) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
      ∀ η' : ℝ, η' < η →
        ∀ θ ∈ closure Θ, ∀ θc ∈ closure Θ, ∀ U Uc : Matrix.unitaryGroup (Fin r) ℂ,
          infidelity (purU hrd lam e θ U) (purU hrd lam e θc Uc) < η' →
            (∃! φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1)),
              ‖joinParam θ φ - joinParam θc 0‖ < κ ∧
                PhaseEq (purU hrd lam e θ U) (purC hrd lam e H Uc θ φ)) ∧
            (∀ φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1)),
              ‖joinParam θ φ - joinParam θc 0‖ < κ →
                PhaseEq (purU hrd lam e θ U) (purC hrd lam e H Uc θ φ) →
                  ‖joinParam θ φ - joinParam θc 0‖ ≤ C * Real.sqrt η') := by
  have := ZhouCompact.unitaryCompact r
  let base : Set (Sys m × Matrix.unitaryGroup (Fin r) ℂ) := closure Θ ×ˢ Set.univ
  let center : Sys m × Matrix.unitaryGroup (Fin r) ℂ → Both m r × Mat r :=
    fun p => (joinParam p.1 0, p.2.val)
  have hb : IsCompact base := hA.isBounded.isCompact_closure.prod isCompact_univ
  have hc : Continuous center := ((join_zero_ct m r).comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)
  have hS := hA.regular.spectral
  have hg : ∀ x ∈ center '' base, ContDiffAt ℝ 1 (ZhouImm.g hrd lam e H) x := by
    rintro _ ⟨⟨θ,U⟩,hθ,rfl⟩
    exact ZhouImm.ct hrd hS hA.isOpen_ext H U (hA.closure_subset hθ.1)
  have hi : ∀ x ∈ center '' base, Function.Injective (fderiv ℝ (ZhouImm.g hrd lam e H) x) := by
    rintro _ ⟨⟨θ,U⟩,hθ,rfl⟩
    exact ZhouImm.inj hrd hS hA.isOpen_ext H U (hA.closure_subset hθ.1) (hp U θ hθ.1)
  obtain ⟨δ,hδ,C,hC,hbound⟩ := ZhouInversion.inverse (hb.image hc) hg hi
  have h2 := ZhouChart.s2 H hH
  obtain ⟨κ₄,hκ₄,hinj⟩ := h2.1
  let κ := min δ (κ₄ / 2)
  have hκ : 0 < κ := lt_min hδ (half_pos hκ₄)
  have hsmall : κ < κ₄ := (min_le_right _ _).trans_lt (half_lt_self hκ₄)
  obtain ⟨η,hη,hnear⟩ := ZhouLocal.s3 hrd Θ Θd ρ lam e hA H
    (ZhouS1.s1 hrd Θ Θd ρ lam e hA) h2 κ₄ hκ₄ hinj κ hκ hsmall
  refine ⟨κ,hκ,η,hη,C,hC,?_⟩
  intro η' hη' θ hθ θc hθc U Uc hf
  refine ⟨hnear θ hθ θc hθc U Uc (hf.trans hη'), ?_⟩
  intro φ hφ heq
  have hmem : (joinParam θc (0 : Param r), Uc.val) ∈ center '' base :=
    ⟨(θc,Uc), ⟨hθc,Set.mem_univ _⟩,rfl⟩
  have h := hbound _ hmem (joinParam θ φ,Uc.val)
    (by rw [norm_fixed]; exact hφ.trans_le (min_le_left _ _))
  simp only [ZhouImm.g, norm_fixed] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  change ‖proj (purC hrd lam e H Uc θ φ) - proj (purC hrd lam e H Uc θc 0)‖ ≤ _
  have hz : purC hrd lam e H Uc θc 0 = purU hrd lam e θc Uc := by
    simp [purC, expChart]
  rw [← ZhouDist.phase heq, hz]
  exact ZhouDist.dist _ _ (ZhouTrace.norm hrd hS (hA.closure_subset hθ) U)
    (ZhouTrace.norm hrd hS (hA.closure_subset hθc) Uc) η' hf

end ZhouStability

open PurifMetrology Matrix

theorem solution {m d r : ℕ} (hrd : r ≤ d)
    (Θ Θd : Set (EuclideanSpace ℝ (Fin m)))
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (hA : AppendixA_Thm2 Θ Θd ρ r lam e)
    (H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ) (hH : IsTracelessHermitianBasis H) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
      ∀ η' : ℝ, η' < η →
        ∀ θ ∈ closure Θ, ∀ θc ∈ closure Θ, ∀ U Uc : Matrix.unitaryGroup (Fin r) ℂ,
          infidelity (purU hrd lam e θ U) (purU hrd lam e θc Uc) < η' →
            (∃! φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1)),
              ‖joinParam θ φ - joinParam θc 0‖ < κ ∧
                PhaseEq (purU hrd lam e θ U) (purC hrd lam e H Uc θ φ)) ∧
            (∀ φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1)),
              ‖joinParam θ φ - joinParam θc 0‖ < κ →
                PhaseEq (purU hrd lam e θ U) (purC hrd lam e H Uc θ φ) →
                  ‖joinParam θ φ - joinParam θc 0‖ ≤ C * Real.sqrt η') := by
  exact ZhouStability.s6 hrd Θ Θd ρ lam e hA H hH
    (ZhouPos.center hrd Θ Θd ρ lam e hA H hH)
