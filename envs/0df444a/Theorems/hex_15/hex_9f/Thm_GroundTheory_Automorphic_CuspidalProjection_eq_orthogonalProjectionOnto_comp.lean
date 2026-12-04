-- Prove2me | Theorems.hex_15.hex_9f.Thm_GroundTheory_Automorphic_CuspidalProjection_eq_orthogonalProjectionOnto_comp
-- name    : GroundTheory.Automorphic.CuspidalProjection.eq_orthogonalProjectionOnto_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:53:48.536301+00:00
-- url     : https://prove2.me/theorems/159ff083-ec93-5828-b7f4-967d6bb853d9
-- title:
--   Cuspidal Projection: eq orthogonal Projection Onto comp
-- statement:
--   The Cuspidal Projection construction uses the eq orthogonal Projection Onto comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/OrthogonalProjectionOntoCompSubtypeL.lean#L91-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/OrthogonalProjectionOntoCompSubtypeL.lean#L91-L94

import Mathlib
import Definitions.hex_a6.hex_8e.Def_GroundTheory_AutomorphicForms_CuspidalProjection_Global
import Definitions.hex_2c.hex_0c.Def_GroundTheory_AutomorphicForms_TraceClass
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_c5.hex_0a.Def_GroundTheory_AutomorphicForms_CuspidalProjection_OrthogonalProjectionOntoCompSubtypeL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise InnerProductSpace ComplexConjugate NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalProjection
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (V : Submodule ℂ H) [CompleteSpace V]

theorem GroundTheory.Automorphic.CuspidalProjection.eq_orthogonalProjectionOnto_comp (T : V →L[ℂ] V) :
    T = V.orthogonalProjectionOnto ∘L (V.subtypeL ∘L T) := by sorry
