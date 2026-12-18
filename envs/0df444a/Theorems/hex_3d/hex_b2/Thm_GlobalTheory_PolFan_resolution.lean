-- Prove2me | Theorems.hex_3d.hex_b2.Thm_GlobalTheory_PolFan_resolution
-- name    : GlobalTheory.PolFan.resolution
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:42:26.246656+00:00
-- url     : https://prove2.me/theorems/3db2eefe-560d-5fd3-9f42-5107f5e7221b
-- title:
--   Pol Fan: resolution
-- statement:
--   The Pol Fan construction uses the resolution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsInvariantSmoothRefinementPolyFan.lean#L13-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsInvariantSmoothRefinementPolyFan.lean#L13-L37

import Mathlib
import Definitions.hex_b5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotIsPrimZero
import Definitions.hex_88.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MaxSimplicialCellMultiplicityLtTopOfIsPolyFanStatement
import Definitions.hex_13.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionLowersMaxCellMultiplicityStatement
import Definitions.hex_82.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAdmissibleFanOfCellMultOneCMFieldStatement
import Definitions.hex_4d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantSmoothRefinementPolyFan
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef
open GlobalTheory GlobalTheory.PolFan

theorem GlobalTheory.PolFan.resolution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (q : ℕ) (φ lab : InvFun (𝓞 E)), (∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X], Dominates H.bar X) → IsPolyFan H.bar q φ → IsTwInv H φ → IsTwInv H lab → SimpLab H.bar q φ lab → ∃ φ' : InvFun (𝓞 E), IsPolFan H.bar q φ' ∧ NoSelfInt H.bar q φ' ∧ IsTwInv H φ' ∧ Subordinate H.bar q φ' φ := by sorry
