-- Prove2me | Theorems.hex_48.hex_76.Thm_Formalism_L2_Ker_I3_JetMomEq_secondMoment_of_idempotentLaw
-- name    : Formalism.L2.Ker.I3.JetMomEq.secondMoment_of_idempotentLaw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:22:23.682485+00:00
-- url     : https://prove2.me/theorems/4876999f-b093-5083-826e-57a4ac3a9cb4
-- title:
--   Jet Mom Eq: second Moment of idempotent Law
-- statement:
--   The Jet Mom Eq construction uses the second Moment of idempotent Law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/JetMomEquiv.lean#L163-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/JetMomEquiv.lean#L163-L165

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
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : IdE D → ℂ) {q : ℕ} [Fact q.Prime]
  (lam : Qbar →+* ℂ_[q]) (Ω : ℂ_[q]) {N N' r : ℕ} (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
  (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E) (μ : Meas q r)

theorem Formalism.L2.Ker.I3.JetMomEq.secondMoment_of_idempotentLaw (h : LocallyConstantJetMomentLawAnyIdempotentLevel B χ lam Ω L L' b μ) : LocallyConstantJetMomentLaw B χ lam Ω L L' b μ := by sorry
