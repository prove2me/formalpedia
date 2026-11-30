-- Prove2me | Theorems.hex_3b.hex_5e.Thm_Formalism_L2_Ker_I3_JetMomEq_splitIntegrality_of_packetIntegrality
-- name    : Formalism.L2.Ker.I3.JetMomEq.splitIntegrality_of_packetIntegrality
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:35:35.026175+00:00
-- url     : https://prove2.me/theorems/3b5e0457-6561-5956-8664-b63135dd1f4d
-- title:
--   Jet Mom Eq: split Integrality of packet Integrality
-- statement:
--   The Jet Mom Eq construction uses the split Integrality of packet Integrality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/JetMomEquiv.lean#L239-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/JetMomEquiv.lean#L239-L243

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
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : IdE D → ℂ)

theorem Formalism.L2.Ker.I3.JetMomEq.splitIntegrality_of_packetIntegrality (h : int22 D B.tor (B.eNat χ)) {q : ℕ} [Fact q.Prime] (lam : Qbar →+* ℂ_[q])
    (hs : JetMomA.SplitK D q) (hd : q ≠ D.host.d) : IntSplit D cc δ B χ q lam := by sorry
