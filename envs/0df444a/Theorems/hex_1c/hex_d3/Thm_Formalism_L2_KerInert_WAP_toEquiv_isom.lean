-- Prove2me | Theorems.hex_1c.hex_d3.Thm_Formalism_L2_KerInert_WAP_toEquiv_isom
-- name    : Formalism.L2.KerInert.WAP.toEquiv_isom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:55:39.678512+00:00
-- url     : https://prove2.me/theorems/1cd3fa86-6088-579d-9d58-ec5e264e9bd7
-- title:
--   WAP: to Equiv isom
-- statement:
--   The WAP construction uses the to Equiv isom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWAPlaces.lean#L329-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWAPlaces.lean#L329-L335

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain TensorProduct Matrix
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.WAP
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.KerInert.WAP.toEquiv_isom {n : ℕ} (γ : GL (Fin n) E) (hγ : star (γ : Matrix (Fin n) (Fin n) E) * γ = 1) :
    toEquiv γ ∈ PI.UG.isom (PI.UG.hStd E n) := by sorry
