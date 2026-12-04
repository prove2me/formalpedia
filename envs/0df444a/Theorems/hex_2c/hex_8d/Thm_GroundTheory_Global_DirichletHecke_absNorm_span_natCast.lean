-- Prove2me | Theorems.hex_2c.hex_8d.Thm_GroundTheory_Global_DirichletHecke_absNorm_span_natCast
-- name    : GroundTheory.Global.DirichletHecke.absNorm_span_natCast
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:25:30.858599+00:00
-- url     : https://prove2.me/theorems/2c8df84b-3c91-5370-82db-d6aa6a9ccff7
-- title:
--   Dirichlet Hecke: abs Norm span nat Cast
-- statement:
--   The Dirichlet Hecke construction uses the abs Norm span nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHecke.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHecke.lean#L16-L18

import Mathlib
import Definitions.hex_28.hex_8e.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeLocal
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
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
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology Filter
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol

theorem GroundTheory.Global.DirichletHecke.absNorm_span_natCast (m : ℕ) : Ideal.absNorm (Ideal.span {(m : 𝓞 ℚ)}) = m := by sorry
