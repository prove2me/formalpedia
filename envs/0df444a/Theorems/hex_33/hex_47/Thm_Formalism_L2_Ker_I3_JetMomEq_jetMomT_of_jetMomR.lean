-- Prove2me | Theorems.hex_33.hex_47.Thm_Formalism_L2_Ker_I3_JetMomEq_jetMomT_of_jetMomR
-- name    : Formalism.L2.Ker.I3.JetMomEq.jetMomT_of_jetMomR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:35:30.51027+00:00
-- url     : https://prove2.me/theorems/3347edb5-6185-5888-b4f5-8d2d7994c6c5
-- title:
--   Jet Mom Eq: jet Mom T of jet Mom R
-- statement:
--   The Jet Mom Eq construction uses the jet Mom T of jet Mom R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/JetMomEquiv.lean#L310-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/JetMomEquiv.lean#L310-L313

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
variable (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (χ : IdE D → ℂ) (q : ℕ) [Fact q.Prime]
  (lam : Qbar →+* ℂ_[q]) (Ω : ℂ_[q])

theorem Formalism.L2.Ker.I3.JetMomEq.jetMomT_of_jetMomR (h : JetMomR) : JetMomT := by sorry
