-- Prove2me | Theorems.hex_43.hex_a8.Thm_PositivityTheory_HtPt_Ch_v_det_le
-- name    : PositivityTheory.HtPt.Ch.v_det_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:27:02.618788+00:00
-- url     : https://prove2.me/theorems/43a84d50-29be-5439-98ba-4c8e74659c4f
-- title:
--   Ch: v det le
-- statement:
--   The Ch construction uses the v det le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/DegLeOfEquiv.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/DegLeOfEquiv.lean#L30-L36

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_b1.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BundleDegreeEqSumValuationsStatement
import Definitions.hex_0d.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubAndQuotientBundlesStatement
import Definitions.hex_83.hex_45.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DegreeInvariantLinearEquivStatement
import Definitions.hex_3c.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DegreeAdditiveSubQuotientStatement
import Definitions.hex_a4.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactFirstTermBundleStatement
import Definitions.hex_15.hex_77.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualLatticeDegreeNegStatement
import Definitions.hex_16.hex_8e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_DegLeOfEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ch
variable {K : Type} [Field K] {C : ACurve K} {V : Type} [AddCommGroup V] [Module K V]

theorem PositivityTheory.HtPt.Ch.v_det_le {i : C.I} {n : ℕ} {b b' : Module.Basis (Fin n) K V} {L L' : AddSubgroup V}
    (h : IsLatOf C i b L) (h' : IsLatOf C i b' L') (hle : L ≤ L') : C.v i (b'.det b) ≤ 1 := by sorry
