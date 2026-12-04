-- Prove2me | Theorems.hex_1f.hex_6a.Thm_Formalism_L2_KerInert_MMOnb_nat_mul_mem
-- name    : Formalism.L2.KerInert.MMOnb.nat_mul_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:23:30.300104+00:00
-- url     : https://prove2.me/theorems/1f6a542b-2131-570f-ace7-efc7885d25f8
-- title:
--   MMOnb: nat mul mem
-- statement:
--   The MMOnb construction uses the nat mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L798-L800
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L798-L800

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_04.hex_a8.Thm_Formalism_L2_Th1_E_Tor_nat_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMOnb
variable {D : D7}
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.FrobeniusOrbits

theorem Formalism.L2.KerInert.MMOnb.nat_mul_mem (D : D7) (n : ℕ) {z : D.host.E} (hz : z ∈ AAs D) : (n : D.host.E) * z ∈ AAs D := by sorry
