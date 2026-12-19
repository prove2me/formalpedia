-- Prove2me | Theorems.hex_38.hex_32.Thm_GroundTheory_PAdicHodge_WAFrac_list_prod_dvd_of_pairwise
-- name    : GroundTheory.PAdicHodge.WAFrac.list_prod_dvd_of_pairwise
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:17:55.137547+00:00
-- url     : https://prove2.me/theorems/3832d9df-013b-5f4f-a4b1-73a0ed998c32
-- title:
--   WAFrac: list prod dvd of pairwise
-- statement:
--   The WAFrac construction uses the list prod dvd of pairwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracMain.lean#L20-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracMain.lean#L20-L36

import Mathlib
import Definitions.hex_fe.hex_f4.Def_GroundTheory_PAdicHodge_WAFracFinal
import Definitions.hex_08.hex_0b.Def_GroundTheory_PAdicHodge_ExistsFactorAnn
import Definitions.hex_68.hex_09.Def_GroundTheory_PAdicHodge_WAFracMain
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob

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
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WABridge WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p

theorem GroundTheory.PAdicHodge.WAFrac.list_prod_dvd_of_pairwise {α A : Type*} [CommRing A] (f : α → A) {w : A} :
    ∀ l : List α, (∀ x ∈ l, f x ∣ w) → l.Pairwise (fun x y => IsCoprime (f x) (f y)) →
      (l.map f).prod ∣ w
  := by sorry
