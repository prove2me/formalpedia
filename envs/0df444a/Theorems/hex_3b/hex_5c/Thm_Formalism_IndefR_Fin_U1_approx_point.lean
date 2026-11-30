-- Prove2me | Theorems.hex_3b.hex_5c.Thm_Formalism_IndefR_Fin_U1_approx_point
-- name    : Formalism.IndefR.Fin.U1.approx_point
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:53:15.812602+00:00
-- url     : https://prove2.me/theorems/3b5c3f27-8817-5b30-8ebc-0b36053a5e88
-- title:
--   U1: approx point
-- statement:
--   The U1 construction uses the approx point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SecondCharacterFact.lean#L112-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SecondCharacterFact.lean#L112-L161

import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_NormNatCastLtOne
import Definitions.hex_1b.hex_10.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SecondCharacterFact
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.InjectiveDecompositionAction NumberField IsDedekindDomain
  Topology Filter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {F : Type} [Field F] [NumberField F]

theorem Formalism.IndefR.Fin.U1.approx_point (Δ : F) (hΔ : Δ ≠ 0) (a b : AF F) (hab : a * a - algebraMap F (AF F) Δ * (b * b) = 1)
    (ε : InfinitePlace F → ℝ) (hε : ∀ w, 0 < ε w) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ρ : HeightOneSpectrum (𝓞 F) → ℝ) (hρ : ∀ v, 0 < ρ v) :
    ∃ P R : F, P * P - Δ * (R * R) = 1 ∧
      (∀ w, ‖(a * algebraMap F (AF F) P + algebraMap F (AF F) Δ * (b * -algebraMap F (AF F) R)).1 w - 1‖ < ε w ∧
        ‖(a * -algebraMap F (AF F) R + b * algebraMap F (AF F) P).1 w‖ < ε w) ∧
      (∀ v ∈ S, ‖(a * algebraMap F (AF F) P + algebraMap F (AF F) Δ * (b * -algebraMap F (AF F) R)).2 v - 1‖ < ρ v ∧
        ‖(a * -algebraMap F (AF F) R + b * algebraMap F (AF F) P).2 v‖ < ρ v) := by sorry
