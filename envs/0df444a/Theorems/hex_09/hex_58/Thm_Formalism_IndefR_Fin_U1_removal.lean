-- Prove2me | Theorems.hex_09.hex_58.Thm_Formalism_IndefR_Fin_U1_removal
-- name    : Formalism.IndefR.Fin.U1.removal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:29:15.784434+00:00
-- url     : https://prove2.me/theorems/09586d47-7004-5f17-b8dc-7d7c7f763c65
-- title:
--   U1: removal
-- statement:
--   The U1 construction uses the removal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FiniteAdeleSndAlgebraMap.lean#L206-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FiniteAdeleSndAlgebraMap.lean#L206-L326

import Definitions.hex_2c.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CircleEqOneOfRePos
import Definitions.hex_62.hex_fb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FiniteAdeleSndAlgebraMap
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
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {D : D7} (δ : D.host.E) (hδ : D.sp.cm.sig δ = -δ) (hδ0 : δ ≠ 0) (Δ : D.host.F)
  (hΔ : algebraMap D.host.F D.host.E Δ = δ * δ)
include hδ hδ0 hΔ

theorem Formalism.IndefR.Fin.U1.removal (lam : FirstPropositionFrame D →* Circle)
    (hsplit : ∀ e, IsSplitIdem D e → ∀ x : FirstPropositionFrame D, SuppAtU D e (x : (AE D)ˣ) → lam x = 1)
    (S : Finset (HeightOneSpectrum (𝓞 D.host.F)))
    (hS : ∀ v ∉ S, ‖(2 : v.adicCompletion D.host.F)‖ = 1 ∧
      ‖algebraMap D.host.F (v.adicCompletion D.host.F) Δ‖ = 1) :
    ∀ (T : Finset (HeightOneSpectrum (𝓞 D.host.F))) (a b : AF D.host.F) (h : a * a - DA Δ * (b * b) = 1),
      (∀ v, v ∉ S → ¬ (‖a.2 v‖ ≤ 1 ∧ ‖b.2 v‖ ≤ 1) → v ∈ T) →
      ∃ (a' b' : AF D.host.F) (h' : a' * a' - DA Δ * (b' * b') = 1),
        lam (mkU δ hδ Δ hΔ h') = lam (mkU δ hδ Δ hΔ h) ∧ a'.1 = a.1 ∧ b'.1 = b.1 ∧
        (∀ v ∈ S, a'.2 v = a.2 v ∧ b'.2 v = b.2 v) ∧ ∀ v ∉ S, ‖a'.2 v‖ ≤ 1 ∧ ‖b'.2 v‖ ≤ 1 := by sorry
