-- Prove2me | Theorems.hex_35.hex_23.Thm_GlobalTheory_LocM_TorCheck_ordGe_pow_iff
-- name    : GlobalTheory.LocM.TorCheck.ordGe_pow_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T09:23:30.52687+00:00
-- url     : https://prove2.me/theorems/3523916b-6bad-51fa-b5e0-b988dc7b4ae2
-- title:
--   Tor Check: ord Ge pow iff
-- statement:
--   The Tor Check construction uses the ord Ge pow iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EqZeroOfApplySelf.lean#L10-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EqZeroOfApplySelf.lean#L10-L25

import Mathlib
import Definitions.hex_97.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIvDOfDefinite
import Definitions.hex_dd.hex_46.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqZeroOfApplySelf
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.TorCheck

theorem GlobalTheory.LocM.TorCheck.ordGe_pow_iff {R : Type} [CommRing R] [IsDomain R] {u : R} (h0 : u ≠ 0) (hu : ¬ IsUnit u) (e a b n : ℕ) (i : ℚ) :
    OrdGe (u ^ e) i n (Ideal.span {u ^ a}) (Ideal.span {u ^ b}) ↔ i * ((a : ℚ) - b) ≤ e * n := by sorry
