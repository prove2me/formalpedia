-- Prove2me | Theorems.hex_2c.hex_e5.Thm_GroundTheory_Global_Quadratic_signChar_apply_of_ne_one
-- name    : GroundTheory.Global.Quadratic.signChar_apply_of_ne_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:00:26.438957+00:00
-- url     : https://prove2.me/theorems/2ce53eda-7d28-52d5-8bfc-61900b422c3d
-- title:
--   Quadratic: sign Char apply of ne one
-- statement:
--   The Quadratic construction uses the sign Char apply of ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/Quadratic.lean#L61-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/Quadratic.lean#L61-L64

import Mathlib
import Definitions.hex_3f.hex_a4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeCorrespondence
import Definitions.hex_d9.hex_7b.Def_GroundTheory_GlobalFields_Artin_OneDimL
import Definitions.hex_e5.hex_85.Def_GroundTheory_GlobalFields_Artin_OneDimExistence
import Definitions.hex_a2.hex_2b.Def_GroundTheory_GlobalFields_Artin_AbelianHecke
import Definitions.hex_96.hex_23.Def_GroundTheory_GlobalFields_Artin_Regular
import Definitions.hex_56.hex_9c.Def_GroundTheory_GlobalFields_AnalyticClassNumber_ClassNumberFormula
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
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
open NumberField IsDedekindDomain Filter Topology Complex NumberField.InfinitePlace NumberField.Units
open scoped Real
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable {G : Type*} [Group G] [Finite G]

theorem GroundTheory.Global.Quadratic.signChar_apply_of_ne_one (hG : Nat.card G = 2) {σ : G} (hσ : σ ≠ 1) :
    signChar hG σ = -1 := by sorry
