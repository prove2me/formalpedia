-- Prove2me | Theorems.hex_2a.hex_ce.Thm_Formalism_L2_KerInert_AlgP_sg_neg_deriv
-- name    : Formalism.L2.KerInert.AlgP.sg_neg_deriv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:42:22.571276+00:00
-- url     : https://prove2.me/theorems/2ace0605-f13c-598e-901d-c4bfbd4afc86
-- title:
--   Alg P: sg neg deriv
-- statement:
--   The Alg P construction uses the sg neg deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L84-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L84-L93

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

theorem Formalism.L2.KerInert.AlgP.sg_neg_deriv (L : PeriodPair) (u : ℂ) :
    deriv (opU L (-u) (sgStar L)) 0 = deriv (opU L u (sgStar L)) 0 := by sorry
