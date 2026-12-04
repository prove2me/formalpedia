-- Prove2me | Theorems.hex_03.hex_a4.Thm_GroundTheory_Global_DirichletHecke_asIdeal_pow_dvd_span_iff
-- name    : GroundTheory.Global.DirichletHecke.asIdeal_pow_dvd_span_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:00:58.979216+00:00
-- url     : https://prove2.me/theorems/03a4eef6-c2d6-5614-8943-43ec0d4f6f92
-- title:
--   Dirichlet Hecke: as Ideal pow dvd span iff
-- statement:
--   The Dirichlet Hecke construction uses the as Ideal pow dvd span iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticDirichletConductor.lean#L264-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticDirichletConductor.lean#L264-L268

import Mathlib
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
import Definitions.hex_ef.hex_47.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticDirichletConductor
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
open IsDedekindDomain NumberField IdeleGroup Topology WithZero
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol

theorem GroundTheory.Global.DirichletHecke.asIdeal_pow_dvd_span_iff (v : HeightOneSpectrum (𝓞 ℚ)) (n m : ℕ) :
    v.asIdeal ^ n ∣ Ideal.span {(m : 𝓞 ℚ)} ↔ prime v ^ n ∣ m := by sorry
