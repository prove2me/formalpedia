-- Prove2me | Theorems.hex_42.hex_e8.Thm_Formalism_MainNotions_BridgeLemma_L1_integrable_of_decay
-- name    : Formalism.MainNotions.BridgeLemma.L1.integrable_of_decay
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:13:57.859127+00:00
-- url     : https://prove2.me/theorems/42e8e136-2733-4725-88e4-b3f33df54c2f
-- title:
--   L1: integrable of decay
-- statement:
--   The L1 construction uses the integrable of decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalL1StatementOfProjectors.lean#L412-L512
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalL1StatementOfProjectors.lean#L412-L512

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
open Formalism.MainNotions.BridgeLemma.L1
open scoped ENNReal

theorem Formalism.MainNotions.BridgeLemma.L1.integrable_of_decay {n : ℕ} (ε : Fin n → Bool) (s : Bool) (f : UJ ε → ℂ) (hf : Continuous f)
    (h1 : ∀ g, ‖f g‖ ≤ 1) (a : ℝ) (ha : ((2 * (n * Fintype.card (SgIx ε s)) : ℕ) : ℝ) < a)
    (hdec : ∀ g, (n : ℝ) * Real.exp 2 + 1 < hsG g →
      ∃ t : ℝ, hsG g ≤ n * Real.exp (2 * t) ∧ ‖f g‖ ≤ Real.exp (-(a * t))) :
    Integrable f (muG ε) := by sorry
