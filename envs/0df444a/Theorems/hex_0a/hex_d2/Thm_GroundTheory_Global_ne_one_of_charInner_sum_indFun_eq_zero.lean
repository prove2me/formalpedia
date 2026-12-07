-- Prove2me | Theorems.hex_0a.hex_d2.Thm_GroundTheory_Global_ne_one_of_charInner_sum_indFun_eq_zero
-- name    : GroundTheory.Global.ne_one_of_charInner_sum_indFun_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:55:40.118728+00:00
-- url     : https://prove2.me/theorems/0ad29e63-b8eb-5bed-b20c-ff437014d9b7
-- title:
--   Global: ne one of char Inner sum ind Fun eq zero
-- statement:
--   The Global construction uses the ne one of char Inner sum ind Fun eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/AbelianHecke.lean#L43-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/AbelianHecke.lean#L43-L58

import Mathlib
import Definitions.hex_68.hex_66.Def_GroundTheory_GlobalFields_Artin_Brauer
import Definitions.hex_e5.hex_85.Def_GroundTheory_GlobalFields_Artin_OneDimExistence
import Definitions.hex_5d.hex_19.Def_GroundTheory_GlobalFields_TateThesis_FiniteOrderParams
import Definitions.hex_a2.hex_2b.Def_GroundTheory_GlobalFields_Artin_AbelianHecke
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain NumberField IntermediateField Filter Topology Set Complex
open GroundTheory GroundTheory.Global
open GroundTheory.LocalField
variable {G : Type*} [Group G] [Fintype G]

theorem GroundTheory.Global.ne_one_of_charInner_sum_indFun_eq_zero {ι : Type*} [Fintype ι] {H : ι → Subgroup G}
    [∀ i, Fintype (H i)] (n : ι → ℕ) (l : ∀ i, H i →* ℂˣ)
    (h : charInner G (∑ i, n i • indFun (H i).subtype (fun k ↦ (l i k : ℂ))) 1 = 0) (i : ι)
    (hi : n i ≠ 0) : l i ≠ 1 := by sorry
