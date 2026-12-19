-- Prove2me | Theorems.hex_0f.hex_cb.Thm_GroundTheory_PAdicHodge_TeichLift_map_tail
-- name    : GroundTheory.PAdicHodge.TeichLift.map_tail
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:09:48.27511+00:00
-- url     : https://prove2.me/theorems/0fcb6f53-5059-50ed-80d7-e20498e3610e
-- title:
--   Teich Lift: map tail
-- statement:
--   The Teich Lift construction uses the map tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L17-L25

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)

theorem GroundTheory.PAdicHodge.TeichLift.map_tail (Ψ : Γ →+* Γ) (g : L → L) (hred : ∀ x, T.red (Ψ x) = g (T.red x))
    (hπ : Ψ T.π = T.π) (hteich : ∀ c, Ψ (T.teich c) = T.teich (g c)) (x : Γ) :
    Ψ (T.tail x) = T.tail (Ψ x) := by sorry
