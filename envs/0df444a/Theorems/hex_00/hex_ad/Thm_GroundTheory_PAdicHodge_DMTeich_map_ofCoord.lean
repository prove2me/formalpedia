-- Prove2me | Theorems.hex_00.hex_ad.Thm_GroundTheory_PAdicHodge_DMTeich_map_ofCoord
-- name    : GroundTheory.PAdicHodge.DMTeich.map_ofCoord
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:16:54.118308+00:00
-- url     : https://prove2.me/theorems/00ad80db-655f-4475-b9f0-6ad1b2aad170
-- title:
--   DMTeich: map of Coord
-- statement:
--   The DMTeich construction uses the map of Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L649-L658
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L649-L658

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.DMTeich
open TeichLift Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
variable {F : T.TeichFrob} (U : FixedUnif F)
open FixedUnif
variable {U}
variable {H : Type*} [AddCommGroup H] [Module T.B H]

theorem GroundTheory.PAdicHodge.DMTeich.map_ofCoord (e : ℕ) (g : H →+ H)
    (hg : ∀ (a : T.B) (x : H), g (a • x) = (⇑F.toB)^[e] a • g x)
    {n : ℕ} (b : Fin n → H) (A : Matrix (Fin n) (Fin n) Γ)
    (hA : ∀ j, g (b j) = ∑ i, algebraMap Γ T.B (A i j) • b i) (x : Fin n → Γ) :
    g (ofCoord T b x) = ofCoord T b (matOp A ((F.φ : Γ →+* Γ) ^ e) x) := by sorry
