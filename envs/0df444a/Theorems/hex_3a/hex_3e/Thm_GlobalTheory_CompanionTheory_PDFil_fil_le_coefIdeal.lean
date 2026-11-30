-- Prove2me | Theorems.hex_3a.hex_3e.Thm_GlobalTheory_CompanionTheory_PDFil_fil_le_coefIdeal
-- name    : GlobalTheory.CompanionTheory.PDFil.fil_le_coefIdeal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:26:09.726821+00:00
-- url     : https://prove2.me/theorems/3a3ef72b-fb81-5742-8a8e-60db9a14e25e
-- title:
--   PDFil: fil le coef Ideal
-- statement:
--   The PDFil construction uses the fil le coef Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DividedPowerPolynomialFiltration.lean#L167-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DividedPowerPolynomialFiltration.lean#L167-L171

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_8f.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerPolynomialFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PDFil
variable {B : Type} [CommRing B] {J : Ideal B}

theorem GlobalTheory.CompanionTheory.PDFil.fil_le_coefIdeal (δ : DividedPowers J) (Q : PDPoly B) (η : DividedPowers (Q.ext J))
    (h : Q.IsStd δ η) (r : ℕ) : GlobalTheory.PDA.fil η r ≤ coefIdeal δ Q r := by sorry
