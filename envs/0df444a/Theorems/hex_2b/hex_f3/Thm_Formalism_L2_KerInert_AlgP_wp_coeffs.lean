-- Prove2me | Theorems.hex_2b.hex_f3.Thm_Formalism_L2_KerInert_AlgP_wp_coeffs
-- name    : Formalism.L2.KerInert.AlgP.wp_coeffs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:41:07.703638+00:00
-- url     : https://prove2.me/theorems/2bf30f38-77d0-55cc-8b4b-5ca2cc196a57
-- title:
--   Alg P: wp coeffs
-- statement:
--   The Alg P construction uses the wp coeffs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L161-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L161-L177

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

theorem Formalism.L2.KerInert.AlgP.wp_coeffs (L : PeriodPair) {P : ℂ} (hP : P ∉ L.lattice) :
    PowerSeries.coeff 0 (taylor0 (fun z => L.weierstrassP (z + P))) = L.weierstrassP P ∧
    PowerSeries.coeff 1 (taylor0 (fun z => L.weierstrassP (z + P))) = L.derivWeierstrassP P ∧
    PowerSeries.coeff 2 (taylor0 (fun z => L.weierstrassP (z + P))) =
      (6 * L.weierstrassP P ^ 2 - L.g₂ / 2) / 2 := by sorry
