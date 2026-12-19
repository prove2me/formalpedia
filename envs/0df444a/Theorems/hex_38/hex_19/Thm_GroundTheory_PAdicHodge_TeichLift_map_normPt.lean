-- Prove2me | Theorems.hex_38.hex_19.Thm_GroundTheory_PAdicHodge_TeichLift_map_normPt
-- name    : GroundTheory.PAdicHodge.TeichLift.map_normPt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:06:00.02295+00:00
-- url     : https://prove2.me/theorems/38192356-4d40-576a-b759-ec94a4903318
-- title:
--   Teich Lift: map norm Pt
-- statement:
--   The Teich Lift construction uses the map norm Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L27-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L27-L52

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

theorem GroundTheory.PAdicHodge.TeichLift.map_normPt (Ψ : Γ →+* Γ) (g : L → L) (hred : ∀ x, T.red (Ψ x) = g (T.red x))
    (hπ : Ψ T.π = T.π) (hteich : ∀ c, Ψ (T.teich c) = T.teich (g c)) (ΨB : T.B →+* T.B)
    (hB : ∀ x, ΨB (algebraMap Γ T.B x) = algebraMap Γ T.B (Ψ x)) {ξ η : T.int}
    (hξ : T.IsPrimOne ξ) (hη : T.IsPrimOne η) (hξη : (η : Γ) = Ψ ξ) :
    ΨB (T.normPt hξ) = T.normPt hη := by sorry
