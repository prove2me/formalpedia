-- Prove2me | Theorems.hex_1c.hex_ea.Thm_Formalism_L2_KerInert_AlgP_altE_nat_mul
-- name    : Formalism.L2.KerInert.AlgP.altE_nat_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:41:52.126491+00:00
-- url     : https://prove2.me/theorems/1cea192c-0229-507e-8538-37f236044b9c
-- title:
--   Alg P: alt E nat mul
-- statement:
--   The Alg P construction uses the alt E nat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L38-L41

import Definitions.hex_e9.hex_79.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKlein
import Definitions.hex_2b.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKleinPf
import Theorems.hex_ae.hex_20.Thm_Formalism_L2_Th1_E_OperatorUThetaLemmas_altE_nat_mul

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

theorem Formalism.L2.KerInert.AlgP.altE_nat_mul (L : PeriodPair) (N : ℕ) (x y : ℂ) : altE L ((N : ℂ) * x) y = (N : ℝ) * altE L x y := by sorry
