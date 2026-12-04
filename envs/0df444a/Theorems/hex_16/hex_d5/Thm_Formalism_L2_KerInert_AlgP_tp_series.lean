-- Prove2me | Theorems.hex_16.hex_d5.Thm_Formalism_L2_KerInert_AlgP_tp_series
-- name    : Formalism.L2.KerInert.AlgP.tp_series
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:41:48.365486+00:00
-- url     : https://prove2.me/theorems/16d5e24b-4210-5e2a-900b-da025b7c3afb
-- title:
--   Alg P: tp series
-- statement:
--   The Alg P construction uses the tp series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L105-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L105-L144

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

theorem Formalism.L2.KerInert.AlgP.tp_series (L : PeriodPair) (P Q : ℂ) (hQ : Q ∉ L.lattice) (hP : P ∉ L.lattice) :
    taylor0 (opU L (P + Q) (sgStar L)) * taylor0 (opU L (P - Q) (sgStar L)) =
      PowerSeries.C (opU L Q (sgStar L) 0 ^ 2) * ((PowerSeries.C (L.weierstrassP Q) +
        PowerSeries.C (-1 : ℂ) * taylor0 (fun z => L.weierstrassP (z + P))) *
          (taylor0 (opU L P (sgStar L)) * taylor0 (opU L P (sgStar L)))) := by sorry
