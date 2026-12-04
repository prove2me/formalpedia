-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContAcr.acr_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:44:47.270696+00:00
-- url     : https://prove2.me/submissions/84a071f8-6bc5-4622-bd5d-ddf1957c956b

import Mathlib
import Definitions.hex_68.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversal
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_7f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFunctionsPeriodRingSeparation
import Theorems.hex_26.hex_3f.Thm_GlobalTheory_CompanionTheory_ContAcr_witt_mem
import Theorems.hex_fb.hex_4d.Thm_CrystallineSemistableComparison_RL_tens
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_09.hex_45.Thm_GroundTheory_PAdicHodge_IsAdicSum_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContAcr
open TopologicalSpace
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.ContAcr
theorem _root_.solution (D : PAlg l) (n : ℕ) (S : Subring (D.Acr n)) (h1 : ∀ a, D.cris n a ∈ S)
    (h2 : ∀ g, D.toAcr n (WittVector.teichmuller l g) ∈ S) (x : D.Acr n) : x ∈ S := by
  have hW : ∀ w : D.W, D.toAcr n w ∈ S := fun w => by
    obtain ⟨t, ht, r, rfl⟩ := witt_mem D (S.comap (D.toAcr n)) h2 n w
    rw [map_add, map_mul, map_pow, map_natCast, D.pow_l_acr, zero_mul, add_zero]
    exact ht
  obtain ⟨z, rfl⟩ := (RL.tens D n).1 x
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact S.zero_mem
  | tmul a w =>
    rw [Algebra.TensorProduct.lift_tmul]
    exact S.mul_mem (h1 a) (hW w)
  | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
end GlobalTheory.CompanionTheory.ContAcr
