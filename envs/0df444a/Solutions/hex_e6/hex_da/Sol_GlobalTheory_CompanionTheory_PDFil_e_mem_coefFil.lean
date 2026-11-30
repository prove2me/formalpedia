-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PDFil.e_mem_coefFil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:27:44.238194+00:00
-- url     : https://prove2.me/submissions/8c5a3e28-8990-4ec7-bf70-18112ee9c21e

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_8f.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerPolynomialFiltration
import Theorems.hex_18.hex_97.Thm_GlobalTheory_LogCris_fil_zero
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PDFil
variable {B : Type} [CommRing B] {J : Ideal B}
namespace GlobalTheory.CompanionTheory.PDFil
theorem _root_.solution (δ : DividedPowers J) (Q : PDPoly B) {n m : ℕ} (h : n ≤ m) :
    Q.e m ∈ coefFil δ Q n := by
  have : (1 : B) ∈ GlobalTheory.PDA.fil δ (n - m) := by
    rw [Nat.sub_eq_zero_of_le h, fil_zero]
    trivial
  simpa using smul_e_mem_coefFil δ Q this
end GlobalTheory.CompanionTheory.PDFil
