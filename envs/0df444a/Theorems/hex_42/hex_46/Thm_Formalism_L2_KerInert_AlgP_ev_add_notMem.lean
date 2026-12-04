-- Prove2me | Theorems.hex_42.hex_46.Thm_Formalism_L2_KerInert_AlgP_ev_add_notMem
-- name    : Formalism.L2.KerInert.AlgP.ev_add_notMem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:40:58.006031+00:00
-- url     : https://prove2.me/theorems/42463122-50bf-5706-bc75-b7af2b6425fc
-- title:
--   Alg P: ev add not Mem
-- statement:
--   The Alg P construction uses the ev add not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L95-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L95-L98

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

theorem Formalism.L2.KerInert.AlgP.ev_add_notMem (L : PeriodPair) {P : ℂ} (hP : P ∉ L.lattice) : ∀ᶠ z in 𝓝 (0 : ℂ), z + P ∉ L.lattice := by sorry
