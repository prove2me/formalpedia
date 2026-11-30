-- Prove2me | Theorems.hex_05.hex_e0.Thm_Formalism_L2_Ker_I3_JetMomEq_liftY_zero
-- name    : Formalism.L2.Ker.I3.JetMomEq.liftY_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:22:03.837213+00:00
-- url     : https://prove2.me/theorems/05e00513-950b-5905-b01c-d1b101612bc3
-- title:
--   Jet Mom Eq: lift Y zero
-- statement:
--   The Jet Mom Eq construction uses the lift Y zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/JetMomEquiv.lean#L135-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/JetMomEquiv.lean#L135-L143

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_83.hex_14.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.I3 Formalism.L2.Ker.I3.JetMomEq
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.Ker.I3.JetMomA
variable {D : D7} {q : ℕ} [Fact q.Prime]

theorem Formalism.L2.Ker.I3.JetMomEq.liftY_zero {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {N N' r : ℕ} (ε : 𝓞 D.host.K)
    (b : Fin r → Matrix (Fin N') (Fin N) D.host.E) (yt : Fin r → Fin (q ^ 0)) :
    liftY D (tor0 D cc δ) δ q 0 ε b yt = 0 := by sorry
