-- Prove2me | solution 1 for GlobalTheory.UnitLemma.Swap.stSum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:58:06.738051+00:00
-- url     : https://prove2.me/submissions/72db188a-0465-4f14-93cb-98be35af2ba3

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e7.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ValIrreducible
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_14.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DualLattice
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightedCountStableLatticesProductDescentGLStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_5a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaGramDetEqOneOfSelfDualLatticeStatement
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgebraProductIdentity
import Theorems.hex_46.hex_98.Thm_GlobalTheory_UnitLemma_Swap_exists_norm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_eb.hex_5d.Thm_GlobalTheory_UnramOrder_exists_norm
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Swap
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Orbit Polynomial
variable {K : UQ}
namespace GlobalTheory.UnitLemma.Swap
theorem _root_.solution (B : InvAlg K) {e : B.A} (hi : e * e = e) (hs : e + B.σ e = 1) (F : B.A → ℚ) (c : ℚ)
    (hF : ∀ x : B.A, IsUnit x → B.σ x = x → F x = c) : ∑ᶠ k : B.Cl, F k.rep = c := by
  have h1 : B.σ ((1 : B.Aˣ) : B.A) = ((1 : B.Aˣ) : B.A) := by rw [Units.val_one, map_one]
  let k₀ : B.Cl := Quot.mk _ ⟨1, h1⟩

  have hall : ∀ k : B.Cl, k = k₀ := by
    intro k
    induction k using Quot.ind with
    | mk x =>
      obtain ⟨u, hu⟩ := exists_norm B hi hs (x.1 : B.A) x.1.isUnit x.2
      exact (Quot.sound ⟨u, by simpa using hu⟩).symm
  have : Unique B.Cl := ⟨⟨k₀⟩, hall⟩
  rw [finsum_unique]
  exact hF _ (Quot.out (default : B.Cl)).1.isUnit (Quot.out (default : B.Cl)).2
end GlobalTheory.UnitLemma.Swap
