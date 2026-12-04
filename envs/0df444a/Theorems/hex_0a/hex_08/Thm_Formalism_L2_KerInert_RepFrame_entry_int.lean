-- Prove2me | Theorems.hex_0a.hex_08.Thm_Formalism_L2_KerInert_RepFrame_entry_int
-- name    : Formalism.L2.KerInert.RepFrame.entry_int
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:14:46.746585+00:00
-- url     : https://prove2.me/theorems/0a08750e-6796-5163-adf0-4ad92bcbc01e
-- title:
--   Rep Frame: entry int
-- statement:
--   The Rep Frame construction uses the entry int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrame.lean#L1195-L1209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrame.lean#L1195-L1209

import Definitions.hex_c1.hex_11.Def_Formalism_LocalToGlobal_InertKernelTheory_FrameLatMap
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_ee.hex_83.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrame
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepFrame
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.Th1.D Formalism.L2.Th1.Top Formalism.L2.KerInert.K1
open Formalism.L2.G.Pend (Frm)
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open scoped Matrix

theorem Formalism.L2.KerInert.RepFrame.entry_int {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k l : ℕ} (Gt Gti : Matrix (Fin k) (Fin k) Qq)
    (hG : Gti * Gt = 1) (A : Matrix (Fin k) (Fin l) Qq) (Gs : Matrix (Fin l) (Fin l) Qq)
    (hmap : ∀ c, A.mulVec (fun x => Gs x c) ∈ Formalism.MainNotions.G.colSpan W Gt) (x : Fin k) (c : Fin l) :
    ∃ w : W, (Gti * A * Gs) x c = algebraMap W Qq w := by sorry
