-- Prove2me | Theorems.hex_25.hex_f5.Thm_GlobalTheory_CuspGeo_FirstMinPos_exists_one_le_norm
-- name    : GlobalTheory.CuspGeo.FirstMinPos.exists_one_le_norm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:17:26.34828+00:00
-- url     : https://prove2.me/theorems/25f5426b-8bdf-599d-a61e-cc1440808257
-- title:
--   First Min Pos: exists one le norm
-- statement:
--   The First Min Pos construction uses the exists one le norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsPosNoShortIntegralVectorFromPoint.lean#L28-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsPosNoShortIntegralVectorFromPoint.lean#L28-L40

import Mathlib
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_9d.hex_e4.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_HeightBoundSetup
import Definitions.hex_57.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPosNoShortIntegralVectorFromPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.S GlobalTheory.CuspGeo GlobalTheory.ClassFin
open scoped Topology
open GlobalTheory GlobalTheory.CuspGeo GlobalTheory.CuspGeo.FirstMinPos
variable (I : AutInst)

theorem GlobalTheory.CuspGeo.FirstMinPos.exists_one_le_norm {a : I.E} (ha : IsIntegral ℤ a) (h0 : a ≠ 0) : ∃ v, 1 ≤ ‖I.φ v a‖ := by sorry
