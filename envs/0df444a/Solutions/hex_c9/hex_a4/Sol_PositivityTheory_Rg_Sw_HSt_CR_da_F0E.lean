-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.CR.da_F0E
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:36:57.185723+00:00
-- url     : https://prove2.me/submissions/80693ad8-950a-40be-8c7c-cc15ed01e0de

import Definitions.hex_b7.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolomorphicScalarSection
import Definitions.hex_fd.hex_df.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_DifferentiableAtFirstCayleyBlock
import Theorems.hex_6c.hex_88.Thm_PositivityTheory_Rg_Sw_HSt_CR_da_entry
import Theorems.hex_69.hex_2a.Thm_PositivityTheory_Rg_Sw_HSt_CR_zOfE_eq
import Theorems.hex_54.hex_44.Thm_PositivityTheory_Rg_Sw_HSt_CR_differentiableAt_first_cayley_block
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.CR
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.HSt
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
theorem solution (m : ℕ) (e : ℤ) (x : M2 n) (h0 : x.det ≠ 0) (h : (u1 x).det ≠ 0) : DifferentiableAt ℂ (holomorphicScalarSection m e) x := by
  have da_matrix : ∀ {f : M2 n → Matrix (Fin n) (Fin n) ℂ} {x : M2 n},
      (∀ i j, DifferentiableAt ℂ (fun y => f y i j) x) → DifferentiableAt ℂ f x := by
    intro f x h
    exact differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => h i j
  have da_apply : ∀ {f : M2 n → Matrix (Fin n) (Fin n) ℂ} {x : M2 n}, DifferentiableAt ℂ f x →
      ∀ (i j : Fin n), DifferentiableAt ℂ (fun y => f y i j) x := by
    intro f x h i j
    exact differentiableAt_pi.1 (differentiableAt_pi.1 h i) j
  have da_mul : ∀ {f g : M2 n → Matrix (Fin n) (Fin n) ℂ} {x : M2 n}, DifferentiableAt ℂ f x →
      DifferentiableAt ℂ g x → DifferentiableAt ℂ (fun y => f y * g y) x := by
    intro f g x hf hg
    refine da_matrix fun i j => ?_
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun k _ => (da_apply hf i k).mul (da_apply hg k j)
  have da_Nm : ∀ x : M2 n, DifferentiableAt ℂ Nm x := by
    intro x
    refine da_matrix fun i j => ?_
    simp only [Nm, Matrix.add_apply, Matrix.smul_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.of_apply,
      smul_eq_mul]
    exact ((da_entry _ _ x).const_mul _).add (da_entry _ _ x)
  have ddet : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {f : M2 n → Matrix ι ι ℂ} {x : M2 n},
      (∀ a b, DifferentiableAt ℂ (fun y => f y a b) x) → DifferentiableAt ℂ (fun y => (f y).det) x := by
    intro ι _ _ f x hf
    have hp : ∀ (s : Finset ι) (σ : Equiv.Perm ι),
        DifferentiableAt ℂ (fun y => ∏ i ∈ s, f y (σ i) i) x := by
      intro s σ
      refine Finset.induction_on s ?_ ?_
      · simp
      · intro a s ha ih
        simp only [Finset.prod_insert ha]
        exact (hf _ _).mul ih
    have e : (fun y => (f y).det) =
        fun y => ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, f y (σ i) i := by
      funext y
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
    rw [e]
    exact DifferentiableAt.fun_sum fun σ _ => (hp _ σ).const_mul _
  have da_det : ∀ {f : M2 n → Matrix (Fin n) (Fin n) ℂ} {x : M2 n}, DifferentiableAt ℂ f x →
      DifferentiableAt ℂ (fun y => (f y).det) x := by
    intro f x hf
    exact ddet (f := f) (da_apply hf)
  have da_inv : ∀ {f : M2 n → Matrix (Fin n) (Fin n) ℂ} {x : M2 n}, DifferentiableAt ℂ f x →
      (f x).det ≠ 0 → DifferentiableAt ℂ (fun y => (f y)⁻¹) x := by
    intro f x hf h
    have hadj : ∀ i j, DifferentiableAt ℂ (fun y => (f y).adjugate i j) x := by
      intro i j
      simp only [Matrix.adjugate_apply]
      refine ddet fun a b => ?_
      simp only [Matrix.updateRow_apply]
      by_cases hab : a = j
      · simp only [hab, if_true]
        exact differentiableAt_const _
      · simp only [hab, if_false]
        exact da_apply hf a b
    have hd : DifferentiableAt ℂ (fun y => ((f y).det)⁻¹) x := (ddet (da_apply hf)).inv h
    refine da_matrix fun i j => ?_
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact hd.mul (hadj i j)
  show DifferentiableAt ℂ (fun y : M2 n => y.det ^ e * (u1 y).det ^ (-(m : ℤ))) x
  exact ((ddet (f := fun y => y) fun a b => da_entry a b x).zpow (Or.inl h0)).mul
    ((da_det (differentiableAt_first_cayley_block x)).zpow (Or.inl h))
