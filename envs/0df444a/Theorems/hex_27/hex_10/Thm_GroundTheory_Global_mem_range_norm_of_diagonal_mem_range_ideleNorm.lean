-- Prove2me | Theorems.hex_27.hex_10.Thm_GroundTheory_Global_mem_range_norm_of_diagonal_mem_range_ideleNorm
-- name    : GroundTheory.Global.mem_range_norm_of_diagonal_mem_range_ideleNorm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:24:11.603159+00:00
-- url     : https://prove2.me/theorems/2710c9d8-076b-5f30-b84e-760ab8057a48
-- title:
--   Global: mem range norm of diagonal mem range idele Norm
-- statement:
--   The Global construction uses the mem range norm of diagonal mem range idele Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/HasseNorm.lean#L17-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/HasseNorm.lean#L17-L47

import Mathlib
import Definitions.hex_ec.hex_04.Def_GroundTheory_GlobalFields_SecondInequality_Cyclic
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_8c.hex_82.Def_GroundTheory_GlobalFields_HasseNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField GroundTheory.GroupCoh Module IsDedekindDomain AdeleBaseChange
universe u
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem GroundTheory.Global.mem_range_norm_of_diagonal_mem_range_ideleNorm [IsCyclic Gal(L/K)] {x : Kˣ}
    (hx : IdeleGroup.diagonal K x ∈ (ideleNorm K L).range) :
    x ∈ (Units.map (Algebra.norm K : L →* K)).range := by sorry
