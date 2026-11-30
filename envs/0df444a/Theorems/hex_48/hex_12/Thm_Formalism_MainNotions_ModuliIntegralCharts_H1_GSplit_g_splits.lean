-- Prove2me | Theorems.hex_48.hex_12.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GSplit_g_splits
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.GSplit.g_splits
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:56:16.442158+00:00
-- url     : https://prove2.me/theorems/481256f2-6ad6-54fb-86fa-67bdd3a5ff09
-- title:
--   GSplit: g splits
-- statement:
--   The GSplit construction uses the g splits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/GSplit.lean#L82-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/GSplit.lean#L82-L85

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GSplit
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open Formalism.BasicNotions

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.GSplit.g_splits (D : D7) (i : Fin 2) :
    (normalizedFactors (Ideal.span {((D.host.g i : ℕ) : 𝓞 D.host.E)})).card = Module.finrank ℚ D.host.E ∧
      (normalizedFactors (Ideal.span {((D.host.g i : ℕ) : 𝓞 D.host.E)})).Nodup := by sorry
