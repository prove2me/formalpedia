-- Prove2me | Theorems.hex_11.hex_e6.Thm_Formalism_L2_KerInert_AlgP_step_rel
-- name    : Formalism.L2.KerInert.AlgP.step_rel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:42:33.895487+00:00
-- url     : https://prove2.me/theorems/11e66a9a-6360-521d-9333-72908c3a8269
-- title:
--   Alg P: step rel
-- statement:
--   The Alg P construction uses the step rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L265-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L265-L278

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

theorem Formalism.L2.KerInert.AlgP.step_rel (L : PeriodPair) (Q : ℂ) (m : ℕ) (hQ : Q ∉ L.lattice) (hP : ((m + 2 : ℕ) : ℂ) * Q ∉ L.lattice) :
    opU L (((m + 3 : ℕ) : ℂ) * Q) (sgStar L) 0 * opU L (((m + 1 : ℕ) : ℂ) * Q) (sgStar L) 0 =
      opU L Q (sgStar L) 0 ^ 2 * ((L.weierstrassP Q - L.weierstrassP (((m + 2 : ℕ) : ℂ) * Q)) *
        opU L (((m + 2 : ℕ) : ℂ) * Q) (sgStar L) 0 ^ 2) ∧
    deriv (opU L (((m + 3 : ℕ) : ℂ) * Q) (sgStar L)) 0 * opU L (((m + 1 : ℕ) : ℂ) * Q) (sgStar L) 0 +
      opU L (((m + 3 : ℕ) : ℂ) * Q) (sgStar L) 0 * deriv (opU L (((m + 1 : ℕ) : ℂ) * Q) (sgStar L)) 0 =
      opU L Q (sgStar L) 0 ^ 2 * ((L.weierstrassP Q - L.weierstrassP (((m + 2 : ℕ) : ℂ) * Q)) *
        (2 * opU L (((m + 2 : ℕ) : ℂ) * Q) (sgStar L) 0 * deriv (opU L (((m + 2 : ℕ) : ℂ) * Q) (sgStar L)) 0) -
          L.derivWeierstrassP (((m + 2 : ℕ) : ℂ) * Q) * opU L (((m + 2 : ℕ) : ℂ) * Q) (sgStar L) 0 ^ 2) := by sorry
