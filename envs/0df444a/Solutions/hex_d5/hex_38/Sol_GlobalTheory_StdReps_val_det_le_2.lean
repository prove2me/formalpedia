-- Prove2me | solution 2 for GlobalTheory.StdReps.val_det_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T06:15:05.041617+00:00
-- url     : https://prove2.me/submissions/c67178f5-6c77-4f76-b19a-5dc3cca35090

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
import Definitions.hex_d6.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardDeterminantUnit
import Definitions.hex_5f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryCarries
import Theorems.hex_fb.hex_8b.Thm_GlobalTheory_Survey_StandardDeterminantUnits_val_det_le_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.StdReps
open Formalism.L2.Col Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [StarRing E]
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {g : Sp E n →ₗ[E] Sp E n}
    (hg : ∀ x ∈ stdAt E n P, g x ∈ stdAt E n P) : P.valuation E (LinearMap.det g) ≤ 1 := by
  first
  | exact (GlobalTheory.Survey.StandardDeterminantUnits.val_det_le_one g hg)
  | (intros; exact (GlobalTheory.Survey.StandardDeterminantUnits.val_det_le_one g hg))
  | (apply GlobalTheory.Survey.StandardDeterminantUnits.val_det_le_one <;> first | assumption | infer_instance)
