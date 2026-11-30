-- Prove2me | Theorems.hex_19.hex_30.Thm_Formalism_MainNotions_BridgeLemma_coef_le_compressed_norm
-- name    : Formalism.MainNotions.BridgeLemma.coef_le_compressed_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:53:48.873128+00:00
-- url     : https://prove2.me/theorems/1930ebd0-5a2e-556b-b69b-54d4d5f71eb4
-- title:
--   Bridge Lemma: coef le compressed norm
-- statement:
--   The Bridge Lemma construction uses the coef le compressed norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalL1StatementOfProjectors.lean#L578-L591
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalL1StatementOfProjectors.lean#L578-L591

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_09.hex_7e.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FrobeniusBoundOfMulNearOne
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_42.hex_aa.Def_Formalism_FlagUnipotentLattices_HalfDifferenceL1Bound
import Definitions.hex_50.hex_6f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_LeadingMinorEqDetSubmatrix
import Definitions.hex_3f.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalL1StatementOfProjectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Metric Kronecker
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.REAL
open L1
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
open scoped InnerProductSpace

theorem Formalism.MainNotions.BridgeLemma.coef_le_compressed_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {E A : H →L[ℂ] H}
    {S : Submodule ℂ H} (hE : IsOrthProjOnto E S) {w : H} (hw : w ∈ S) (hw1 : ‖w‖ = 1) :
    ‖⟪w, A w⟫_ℂ‖ ≤ ‖E.comp (A.comp E)‖ := by sorry
