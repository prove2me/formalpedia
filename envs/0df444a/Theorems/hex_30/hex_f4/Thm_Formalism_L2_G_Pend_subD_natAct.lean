-- Prove2me | Theorems.hex_30.hex_f4.Thm_Formalism_L2_G_Pend_subD_natAct
-- name    : Formalism.L2.G.Pend.subD_natAct
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T17:17:54.081514+00:00
-- url     : https://prove2.me/theorems/30f4700d-fa05-5a5c-a8d7-2b7ec024627d
-- title:
--   Pend: sub D nat Act
-- statement:
--   The Pend construction uses the sub D nat Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L759-L804
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L759-L804

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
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
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
set_option maxHeartbeats 1000000

theorem Formalism.L2.G.Pend.subD_natAct (j : ℕ) (A : ∀ v : Fin (X.Pj j).nV, GL (Fin ((X.Pj j).m + 1)) ((X.Pj j).Qq v)) (G : (X.Pj j).Xsp)
    (hO : OddDeg X j G) :
    subD X Kc j ((X.Pj j).natAct A G) = cD X Kc j (algebraMap X.G.Kf Kc (s0 X j A) * s1 X Kc j (glAt X j A)) *
      lamB X Kc j (fun v => (glAt X j A v)⁻¹) (subD X Kc j G) := by sorry
