-- Prove2me | Theorems.hex_47.hex_00.Thm_Formalism_L2_KerInert_WAP_locInt_of_tens
-- name    : Formalism.L2.KerInert.WAP.locInt_of_tens
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:55:22.7797+00:00
-- url     : https://prove2.me/theorems/4700273e-9034-5451-9910-2ff1a166bb4a
-- title:
--   WAP: loc Int of tens
-- statement:
--   The WAP construction uses the loc Int of tens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWAPlaces.lean#L252-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWAPlaces.lean#L252-L273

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
variable {v : HeightOneSpectrum (𝓞 (fixF E))}

theorem Formalism.L2.KerInert.WAP.locInt_of_tens (θ : 𝓞 E) {x : E}
    (hx : PI.UnitaryApproxDefs.inclE (F := fixF E) (v.adicCompletion (fixF E)) x ∈
      PI.UnitaryApproxDefs.tensInt (F := fixF E) (v.adicCompletion (fixF E)) (PI.UnitaryApproxDefs.intOE E)
        (v.adicCompletionIntegers (fixF E)).toSubring) :
    LocInt v (((θ : E) - star (θ : E)) * x) := by sorry
