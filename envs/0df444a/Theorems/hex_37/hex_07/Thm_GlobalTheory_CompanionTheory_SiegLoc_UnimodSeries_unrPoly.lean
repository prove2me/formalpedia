-- Prove2me | Theorems.hex_37.hex_07.Thm_GlobalTheory_CompanionTheory_SiegLoc_UnimodSeries_unrPoly
-- name    : GlobalTheory.CompanionTheory.SiegLoc.UnimodSeries.unrPoly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:10:14.472502+00:00
-- url     : https://prove2.me/theorems/3707390c-950b-58dd-baff-6aa3f9dc341e
-- title:
--   Unimod Series: unr Poly
-- statement:
--   The Unimod Series construction uses the unr Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedFormulaPolynomialGen.lean#L91-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedFormulaPolynomialGen.lean#L91-L164

import Mathlib
import Definitions.hex_91.hex_52.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenOf
import Definitions.hex_41.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardPreimageHom
import Definitions.hex_a3.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeriesEqDens
import Definitions.hex_d1.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianCharacterOrthogonality
import Definitions.hex_6d.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianRepCountFourierExpansion
import Definitions.hex_06.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedFormulaPolynomialGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory.PfSWUS.Loc GlobalTheory.CompanionTheory.LocalDens Filter Topology Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegLoc GlobalTheory.CompanionTheory.SiegLoc.UnimodSeries
variable {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.SiegLoc.UnimodSeries.unrPoly : PositivityTheory.PfSWUS.Loc.UnrFormula → PositivityTheory.SiegelWeilFormula.Gen.UnrPoly := by sorry
