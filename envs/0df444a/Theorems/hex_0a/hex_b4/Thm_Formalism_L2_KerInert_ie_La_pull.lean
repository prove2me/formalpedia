-- Prove2me | Theorems.hex_0a.hex_b4.Thm_Formalism_L2_KerInert_ie_La_pull
-- name    : Formalism.L2.KerInert.ie_La_pull
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:15:59.491525+00:00
-- url     : https://prove2.me/theorems/0ab428b8-7efb-53a8-8e8f-957b1f7ef99a
-- title:
--   Ker Inert: ie La pull
-- statement:
--   The Ker Inert construction uses the ie La pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntEasy.lean#L187-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntEasy.lean#L187-L197

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_35.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntEasy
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
variable {D : D7}
variable {N N' : ℕ}
variable (cc : Ideal (𝓞 D.host.K)) (δ : ℂ)

theorem Formalism.L2.KerInert.ie_La_pull (γ : Matrix (Fin N) (Fin N) D.host.E) (γ' : Matrix (Fin N') (Fin N') D.host.E)
    (h1' : (letI := D.host.cmStar; star γ' * γ') = 1) (M : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
    (M' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) :
    La D (tor0 D cc δ) (SDLat.smulLat γ M) (SDLat.smulLat γ' M') ≤
      (La D (tor0 D cc δ) M M').comap (ieTPullHom cc δ γ γ') := by sorry
