-- Prove2me | Theorems.hex_08.hex_2c.Thm_Formalism_L2_KerInert_ie_yy_pull
-- name    : Formalism.L2.KerInert.ie_yy_pull
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:40:00.784484+00:00
-- url     : https://prove2.me/theorems/082c1647-56f1-568b-b6d9-3f1b41f9d07d
-- title:
--   Ker Inert: ie yy pull
-- statement:
--   The Ker Inert construction uses the ie yy pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntEasy.lean#L136-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntEasy.lean#L136-L149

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

theorem Formalism.L2.KerInert.ie_yy_pull (γ : Matrix (Fin N) (Fin N) D.host.E) (γ' : Matrix (Fin N') (Fin N') D.host.E)
    (h1' : (letI := D.host.cmStar; star γ' * γ') = 1) {M : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    {M' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)} {A : Matrix (Fin N') (Fin N) D.host.E}
    (hA : A ∈ YYl D (SDLat.smulLat γ M) (SDLat.smulLat γ' M')) :
    (letI := D.host.cmStar; star γ' * A * γ) ∈ YYl D M M' := by sorry
