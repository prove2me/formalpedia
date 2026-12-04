-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LBoundProof.mul_le_sq_add_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:48:36.625828+00:00
-- url     : https://prove2.me/submissions/769f441e-dac0-4c1b-b18c-5a4f30332ede

import Mathlib
import Definitions.hex_de.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_SFunOf
import Definitions.hex_ab.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulLeSqAddSq
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1 PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E1
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LBoundProof
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace GlobalTheory.CompanionTheory.LBoundProof
theorem _root_.solution (p q : ℝ≥0∞) : p * q ≤ p ^ 2 + q ^ 2 := by
  rcases le_total p q with h | h
  · calc p * q ≤ q * q := by gcongr
      _ = q ^ 2 := (sq q).symm
      _ ≤ _ := le_add_self
  · calc p * q ≤ p * p := by gcongr
      _ = p ^ 2 := (sq p).symm
      _ ≤ _ := le_self_add
end GlobalTheory.CompanionTheory.LBoundProof
