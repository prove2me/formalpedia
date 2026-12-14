-- Prove2me | solution 1 for GaussRepeaterNoGo.fock_weyl_operator_action
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T08:21:45.504492+00:00
-- url     : https://prove2.me/submissions/582ea5f8-3648-4885-b88b-5f5224d0b553

import Mathlib
import Theorems.hex_c6.hex_fc.Thm_BosonicLearn_displacementMatrix_unitary
import Theorems.hex_2f.hex_97.Thm_BosonicLearn_displacementMatrix_prod_mul
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14

open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

namespace GaussRepeaterNoGo

/-- A dense orbit and another orbit with its Gram kernel determine an isometric intertwiner.
The common scalar action is the phase in the Weyl relation when the orbits consist of
Weyl displacements of the vacuum and a symplectically transformed vacuum. -/
theorem isometric_intertwiner_of_dense_gram {ι J H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (f g : ι → H) (hd : Dense (Submodule.span ℂ (Set.range f) : Set H))
    (hGram : ∀ i k, inner ℂ (f i) (f k) = inner ℂ (g i) (g k))
    (A B : J → H →L[ℂ] H) (shift : J → ι → ι) (phase : J → ι → ℂ)
    (hA : ∀ j i, A j (f i) = phase j i • f (shift j i))
    (hB : ∀ j i, B j (g i) = phase j i • g (shift j i)) :
    ∃ U : H →ₗᵢ[ℂ] H, (∀ i, U (f i) = g i) ∧ ∀ j x, U (A j x) = B j (U x) := by
  classical
  let F := Finsupp.linearCombination ℂ f
  let G := Finsupp.linearCombination ℂ g
  have hFD : DenseRange F := by
    change Dense (LinearMap.range F : Set H)
    rwa [Finsupp.range_linearCombination]
  have hNorm (a : ι →₀ ℂ) : ‖G a‖ = ‖F a‖ := by
    have h : inner ℂ (G a) (G a) = inner ℂ (F a) (F a) := by
      simp only [F,G,Finsupp.linearCombination_apply,Finsupp.sum, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, hGram]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    change ((‖G a‖ : ℝ) : ℂ)^2 = ((‖F a‖ : ℝ) : ℂ)^2 at h
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact_mod_cast h
  let T := G.extendOfNorm F
  have hTF (a : ι →₀ ℂ) : T (F a) = G a :=
    LinearMap.extendOfNorm_eq hFD ⟨1, fun b => by simp [hNorm b]⟩ a
  have hTN (x : H) : ‖T x‖ = ‖x‖ := by
    refine hFD.induction (fun x hx => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) x
    obtain ⟨a,rfl⟩ := hx
    rw [hTF,hNorm]
  let U : H →ₗᵢ[ℂ] H := ⟨T.toLinearMap,hTN⟩
  have hU (i : ι) : U (f i) = g i := by
    simpa [F,G,U] using hTF (Finsupp.single i 1)
  refine ⟨U,hU,fun j x => ?_⟩
  have hLin : (T.comp (A j)).toLinearMap.comp F = ((B j).comp T).toLinearMap.comp F := by
    apply Finsupp.lhom_ext
    intro i c
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      F, Finsupp.linearCombination_single, map_smul]
    change c • U (A j (f i)) = c • B j (U (f i))
    rw [hA, map_smul, hU, hU, hB]
  refine hFD.induction (fun y hy => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) x
  obtain ⟨a,rfl⟩ := hy
  exact DFunLike.congr_fun hLin a

end GaussRepeaterNoGo

open Matrix
open scoped ENNReal
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

namespace GaussRepeaterNoGo

private noncomputable def numberBasis (I : Type) : HilbertBasis I ℂ (Hilbert I) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

private theorem numberBasis_apply {I : Type} [DecidableEq I] (i j : I) :
    numberBasis I i j = if j = i then 1 else 0 := by
  rw [← (numberBasis I).repr_symm_single i]
  change lp.single (E := fun _ : I => ℂ) 2 i (1 : ℂ) j = _
  simp [lp.single_apply,Pi.single_apply]

/-- A kernel whose columns have Kronecker Gram matrix acts isometrically on the full occupation space. -/
theorem kernel_isometry_of_orthonormal_columns {I : Type} [DecidableEq I] (M : Matrix I I ℂ)
    (hM : ∀ i j, HasSum (fun k => star (M k i) * M k j) (if i = j then 1 else 0)) :
    ∃ U : Hilbert I →ₗᵢ[ℂ] Hilbert I, ∀ x i, HasSum (fun j => M i j * x j) (U x i) := by
  have hs (j : I) : Summable (fun k => ‖M k j‖ ^ (2 : ℝ≥0∞).toReal) := by
    have h := Complex.reCLM.hasSum (hM j j)
    simpa only [Complex.reCLM_apply, Complex.star_def, if_pos rfl, Complex.one_re, mul_comm,
      Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm, ENNReal.toReal_ofNat, Real.rpow_two] using h.summable
  let g (j : I) : Hilbert I := ⟨fun k => M k j, (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr (hs j)⟩
  let f := numberBasis I
  have hGram (i j : I) : inner ℂ (f i) (f j) = inner ℂ (g i) (g j) := by
    rw [orthonormal_iff_ite.mp f.orthonormal]
    rw [lp.inner_eq_tsum]
    rw [← (hM i j).tsum_eq]
    apply tsum_congr
    intro k
    rw [RCLike.inner_apply]
    change star (M k i) * M k j = M k j * star (M k i)
    ac_rfl
  have hf : Dense (Submodule.span ℂ (Set.range f) : Set (Hilbert I)) := by
    rw [dense_iff_closure_eq]
    change ((Submodule.span ℂ (Set.range f)).topologicalClosure : Set (Hilbert I)) = _
    rw [f.dense_span]
    rfl
  obtain ⟨U,hU,_⟩ := isometric_intertwiner_of_dense_gram (J := Empty) f g hf hGram
    Empty.elim Empty.elim (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
  refine ⟨U,fun x i => ?_⟩
  have h := (lp.evalCLM ℂ (fun _ : I => ℂ) 2 i).hasSum (U.toContinuousLinearMap.hasSum (f.hasSum_repr x))
  refine h.congr_fun fun j => ?_
  have hj : f.repr x j = x j := rfl
  change M i j * x j = (U (f.repr x j • f j)) i
  rw [map_smul,hU,hj]
  change M i j * x j = x j * M i j
  ac_rfl

private noncomputable def productDisplacement {I : Type} [Fintype I] (a : I → ℂ) :
    Matrix (Occupation I) (Occupation I) ℂ := fun u v => ∏ j, displacementMatrix (a j) (u j) (v j)

private theorem productDisplacement_columns {I : Type} [Fintype I] [DecidableEq I] (a : I → ℂ)
    (hStar : ∀ z u v, displacementMatrix (-z) u v = star (displacementMatrix z v u))
    (hZero : ∀ u v, displacementMatrix 0 u v = if u = v then 1 else 0)
    (hMul : ∀ (a b : I → ℂ) (u v : Occupation I),
      HasSum (fun w => productDisplacement a u w * productDisplacement b w v)
        (∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2) * displacementMatrix (a j + b j) (u j) (v j)))
    (u v : Occupation I) :
    HasSum (fun w => star (productDisplacement a w u) * productDisplacement a w v) (if u = v then 1 else 0) := by
  have hleft (w : Occupation I) : productDisplacement (-a) u w = star (productDisplacement a w u) := by
    unfold productDisplacement
    simp [star_prod,hStar]
  have hr (j : I) : (-a j * star (a j) - star (-a j) * a j) / 2 = 0 := by
    simp only [star_neg]
    ring
  have h := hMul (-a) a u v
  simp only [hleft,hr,Complex.exp_zero,one_mul,Pi.neg_apply,neg_add_cancel,hZero] at h
  by_cases huv : u = v
  · subst v
    simpa using h
  · obtain ⟨j,hj⟩ : ∃ j, u j ≠ v j := by simpa [funext_iff] using huv
    have hp : (∏ j, if u j = v j then (1 : ℂ) else 0) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
    rw [hp] at h
    simpa [huv] using h

/-- The product of number-basis Weyl matrices gives an actual isometric operator in the full Fock space. -/
theorem product_displacement_isometric_action_core {I : Type} [Fintype I] [DecidableEq I]
    (a : I → ℂ)
    (hStar : ∀ z u v, displacementMatrix (-z) u v = star (displacementMatrix z v u))
    (hZero : ∀ u v, displacementMatrix 0 u v = if u = v then 1 else 0)
    (hMul : ∀ (a b : I → ℂ) (u v : Occupation I),
      HasSum (fun w => productDisplacement a u w * productDisplacement b w v)
        (∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2) * displacementMatrix (a j + b j) (u j) (v j))) :
    ∃ U : Hilbert (Occupation I) →ₗᵢ[ℂ] Hilbert (Occupation I),
      ∀ x u, HasSum (fun v => productDisplacement a u v * x v) (U x u) :=
  kernel_isometry_of_orthonormal_columns _ (productDisplacement_columns a hStar hZero hMul)

private noncomputable def displacementPhase {I : Type} [Fintype I] (a b : I → ℂ) : ℂ :=
  ∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2)

private theorem matrix_action_on_number {I : Type} [DecidableEq I] (M : Matrix I I ℂ)
    (U : Hilbert I →ₗᵢ[ℂ] Hilbert I) (hU : ∀ x i, HasSum (fun j => M i j * x j) (U x i)) (i j : I) :
    U (numberBasis I j) i = M i j := by
  have h := (hU (numberBasis I j) i).tsum_eq.symm
  rw [h, tsum_eq_single j]
  · simp [numberBasis_apply]
  · intro k hk
    simp [numberBasis_apply,hk]

/-- A Fock-space action of all displacement kernels satisfying the Weyl multiplication law. -/
theorem product_displacement_weyl_action_core {I : Type} [Fintype I] [DecidableEq I]
    (hStar : ∀ z u v, displacementMatrix (-z) u v = star (displacementMatrix z v u))
    (hZero : ∀ u v, displacementMatrix 0 u v = if u = v then 1 else 0)
    (hMul : ∀ (a b : I → ℂ) (u v : Occupation I),
      HasSum (fun w => productDisplacement a u w * productDisplacement b w v)
        (∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2) * displacementMatrix (a j + b j) (u j) (v j))) :
    ∃ W : (I → ℂ) → Hilbert (Occupation I) →ₗᵢ[ℂ] Hilbert (Occupation I),
      (∀ a x u, HasSum (fun v => productDisplacement a u v * x v) (W a x u)) ∧
      W 0 = LinearIsometry.id ∧
      ∀ a b x, W a (W b x) = displacementPhase a b • W (a+b) x := by
  classical
  choose W hW using fun a => product_displacement_isometric_action_core a hStar hZero hMul
  have hcol (a : I → ℂ) (u v : Occupation I) := matrix_action_on_number _ (W a) (hW a) u v
  have h0 (u v : Occupation I) : productDisplacement 0 u v = if u = v then 1 else 0 := by
    unfold productDisplacement
    simp only [Pi.zero_apply,hZero]
    split_ifs with huv
    · subst v; simp
    · obtain ⟨i,hi⟩ : ∃ i, u i ≠ v i := by simpa [funext_iff] using huv
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  refine ⟨W,hW,?_,?_⟩
  · ext x u
    have hx := (hW 0 x u).tsum_eq.symm
    change W 0 x u = x u
    rw [hx,tsum_eq_single u]
    · simp [h0]
    · intro v hv
      simp [h0, Ne.symm hv]
  · intro a b x
    have he (v : Occupation I) : W a (W b (numberBasis (Occupation I) v)) =
        displacementPhase a b • W (a+b) (numberBasis (Occupation I) v) := by
      ext u
      change W a (W b (numberBasis (Occupation I) v)) u =
          displacementPhase a b * W (a+b) (numberBasis (Occupation I) v) u
      rw [hcol (a+b)]
      have h := hW a (W b (numberBasis (Occupation I) v)) u
      simp_rw [hcol b] at h
      refine h.unique ?_
      simpa only [displacementPhase,productDisplacement,← Finset.prod_mul_distrib,Pi.add_apply] using hMul a b u v
    let F := (W a).toContinuousLinearMap.comp (W b).toContinuousLinearMap
    let G := displacementPhase a b • (W (a+b)).toContinuousLinearMap
    have hx := (numberBasis (Occupation I)).hasSum_repr x
    have hF := F.hasSum hx
    have hG := G.hasSum hx
    change F x = G x
    apply hF.unique
    exact hG.congr_fun (fun v => by
      rw [map_smul,map_smul]
      exact congrArg (fun w : Hilbert (Occupation I) => (numberBasis (Occupation I)).repr x v • w) (he v))


end GaussRepeaterNoGo


namespace GaussRepeaterNoGo

theorem _root_.solution {I : Type} [Fintype I] [DecidableEq I] :
    ∃ W : (I → ℂ) → Hilbert (Occupation I) →ₗᵢ[ℂ] Hilbert (Occupation I),
      (∀ (a : I → ℂ) (x : Hilbert (Occupation I)) (u : Occupation I),
        HasSum (fun v : Occupation I => (∏ i, displacementMatrix (a i) (u i) (v i)) * x v) (W a x u)) ∧
      W 0 = LinearIsometry.id ∧
      ∀ (a b : I → ℂ) (x : Hilbert (Occupation I)),
        W a (W b x) = (∏ i, Complex.exp ((a i * star (b i) - star (a i) * b i) / 2)) • W (a+b) x := by
  refine product_displacement_weyl_action_core ?_ ?_ ?_
  · intro z u v
    exact (BosonicLearn.displacementMatrix_unitary z u v).1
  · intro u v
    exact (BosonicLearn.displacementMatrix_unitary 0 u v).2.1
  · intro a b u v
    exact (BosonicLearn.displacementMatrix_prod_mul a b u v).2

end GaussRepeaterNoGo
