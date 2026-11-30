-- Prove2me | Theorems.hex_00.hex_19.Thm_Formalism_L2_Geo_wt_unique
-- name    : Formalism.L2.Geo.wt_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:48:13.654739+00:00
-- url     : https://prove2.me/theorems/00197dda-7faf-5bc2-b2a3-6b3f73629a01
-- title:
--   Geo: wt unique
-- statement:
--   The Geo construction uses the wt unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/InstAddCommSemigroupWt.lean#L52-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/InstAddCommSemigroupWt.lean#L52-L72

import Mathlib
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_47.hex_ee.Def_Formalism_LocalToGlobal_LatticeGeometry_ArVolEqOfNef
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_a7.hex_6c.Def_Formalism_LocalToGlobal_LatticeGeometry_InstAddCommSemigroupWt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Geo
variable {D : D7} {j : ℕ}

theorem Formalism.L2.Geo.wt_unique {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) {w w' : WeightFamilies.Wt D j} (hn : w.n = w'.n)
    (h : wtOf w = wtOf w') : w = w' := by sorry
