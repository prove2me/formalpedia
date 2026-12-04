-- Prove2me | Theorems.hex_08.hex_63.Thm_GroundTheory_PAdicHodge_ACris_map_sub_sum_eq_of_eq
-- name    : GroundTheory.PAdicHodge.ACris.map_sub_sum_eq_of_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:07:33.109479+00:00
-- url     : https://prove2.me/theorems/086347a5-dfa3-5e87-9304-e8e55c3b051a
-- title:
--   ACris: map sub sum eq of eq
-- statement:
--   The ACris construction uses the map sub sum eq of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummer.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAKummer.lean#L28-L33

import Mathlib
import Definitions.hex_77.hex_e4.Def_GroundTheory_PAdicHodge_WAKummerBCris
import Definitions.hex_ee.hex_6b.Def_GroundTheory_PAdicHodge_WAKummer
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
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable {R : Type*} [CommRing R]
omit hp

theorem GroundTheory.PAdicHodge.ACris.map_sub_sum_eq_of_eq (F : R →+* R) {n : ℕ} (a L : Fin n → R) (ha : ∀ i, F (a i) = a i)
    (hL : ∀ i, F (L i) = (p : R) * L i) {y : R} (hy : F y = (p : R) * y) :
    F (y - ∑ i, a i * L i) = (p : R) * (y - ∑ i, a i * L i) := by sorry
