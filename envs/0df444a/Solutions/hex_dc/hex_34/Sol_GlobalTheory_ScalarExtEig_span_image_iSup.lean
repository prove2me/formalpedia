-- Prove2me | solution 1 for GlobalTheory.ScalarExtEig.span_image_iSup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:52:10.749993+00:00
-- url     : https://prove2.me/submissions/cf5d824c-e473-4f03-a5d7-dcca7bb1d48d

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_5e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigAtInfRangeNeBotOfMemSpan
import Definitions.hex_22.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanImageMaxGenEigenspace
import Theorems.hex_60.hex_88.Thm_GlobalTheory_ScalarExtEig_span_image_span
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Col
open GlobalTheory GlobalTheory.ScalarExtEig
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module ℂ W]
  {σ : K →+* ℂ} (j : V →ₛₗ[σ] W)
namespace GlobalTheory.ScalarExtEig
theorem _root_.solution {κ : Sort*} (U : κ → Submodule K V) :
    Submodule.span ℂ (j '' ((⨆ i, U i : Submodule K V) : Set V))
      = ⨆ i, Submodule.span ℂ (j '' (U i : Set V)) := by
  rw [Submodule.iSup_eq_span, span_image_span, Set.image_iUnion, Submodule.span_iUnion]
end GlobalTheory.ScalarExtEig
