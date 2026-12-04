-- Prove2me | Theorems.hex_06.hex_43.Thm_Formalism_L2_KerInert_AlgP_series_rel
-- name    : Formalism.L2.KerInert.AlgP.series_rel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:41:22.591764+00:00
-- url     : https://prove2.me/theorems/06436708-9345-58a0-92aa-76c66304a916
-- title:
--   Alg P: series rel
-- statement:
--   The Alg P construction uses the series rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L204-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L204-L231

import Definitions.hex_e9.hex_79.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKlein
import Definitions.hex_2b.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKleinPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open scoped ComplexConjugate Topology
open Formalism.L2.KerInert.AlgP
open Formalism.L2.Th1.F

theorem Formalism.L2.KerInert.AlgP.series_rel (A B W G : PowerSeries ℂ) (c p : ℂ)
    (h : A * B = PowerSeries.C c * ((PowerSeries.C p + PowerSeries.C (-1 : ℂ) * W) * (G * G))) :
    PowerSeries.coeff 0 A * PowerSeries.coeff 0 B =
      c * ((p - PowerSeries.coeff 0 W) * (PowerSeries.coeff 0 G * PowerSeries.coeff 0 G)) ∧
    PowerSeries.coeff 0 A * PowerSeries.coeff 1 B + PowerSeries.coeff 1 A * PowerSeries.coeff 0 B =
      c * ((p - PowerSeries.coeff 0 W) * (2 * PowerSeries.coeff 0 G * PowerSeries.coeff 1 G) -
        PowerSeries.coeff 1 W * (PowerSeries.coeff 0 G * PowerSeries.coeff 0 G)) ∧
    PowerSeries.coeff 0 A * PowerSeries.coeff 2 B + PowerSeries.coeff 1 A * PowerSeries.coeff 1 B +
        PowerSeries.coeff 2 A * PowerSeries.coeff 0 B =
      c * ((p - PowerSeries.coeff 0 W) * (2 * PowerSeries.coeff 0 G * PowerSeries.coeff 2 G +
          PowerSeries.coeff 1 G * PowerSeries.coeff 1 G) -
        PowerSeries.coeff 1 W * (2 * PowerSeries.coeff 0 G * PowerSeries.coeff 1 G) -
        PowerSeries.coeff 2 W * (PowerSeries.coeff 0 G * PowerSeries.coeff 0 G)) := by sorry
