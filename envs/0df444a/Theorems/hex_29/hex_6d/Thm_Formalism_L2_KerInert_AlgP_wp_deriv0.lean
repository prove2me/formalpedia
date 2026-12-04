-- Prove2me | Theorems.hex_29.hex_6d.Thm_Formalism_L2_KerInert_AlgP_wp_deriv0
-- name    : Formalism.L2.KerInert.AlgP.wp_deriv0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:41:28.128393+00:00
-- url     : https://prove2.me/theorems/296d27fe-bae5-51e4-8875-bb44df2e15cb
-- title:
--   Alg P: wp deriv0
-- statement:
--   The Alg P construction uses the wp deriv0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L199-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L199-L202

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

theorem Formalism.L2.KerInert.AlgP.wp_deriv0 (L : PeriodPair) {P : ℂ} (hP : P ∉ L.lattice) :
    deriv (fun z => L.weierstrassP (z + P)) 0 = L.derivWeierstrassP P := by sorry
