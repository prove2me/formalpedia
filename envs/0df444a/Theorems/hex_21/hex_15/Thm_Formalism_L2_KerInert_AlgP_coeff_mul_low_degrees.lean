-- Prove2me | Theorems.hex_21.hex_15.Thm_Formalism_L2_KerInert_AlgP_coeff_mul_low_degrees
-- name    : Formalism.L2.KerInert.AlgP.coeff_mul_low_degrees
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:41:13.801178+00:00
-- url     : https://prove2.me/theorems/2115787e-57db-5bfe-95f8-d64285c55339
-- title:
--   Alg P: coeff mul low degrees
-- statement:
--   The Alg P construction uses the coeff mul low degrees property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L146-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L146-L153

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

theorem Formalism.L2.KerInert.AlgP.coeff_mul_low_degrees (f g : PowerSeries ℂ) :
    PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g ∧
    PowerSeries.coeff 1 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 1 f * PowerSeries.coeff 0 g ∧
    PowerSeries.coeff 2 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 2 g +
      PowerSeries.coeff 1 f * PowerSeries.coeff 1 g + PowerSeries.coeff 2 f * PowerSeries.coeff 0 g := by sorry
