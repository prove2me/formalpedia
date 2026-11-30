-- Prove2me | solution 1 for GlobalTheory.LocalThetaGL.tensorInd_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:52:46.980289+00:00
-- url     : https://prove2.me/submissions/98ae2346-dffa-49e7-9c6a-cca5eca08c00

import Mathlib
import Definitions.hex_16.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilTensorLiftConclusion
import Definitions.hex_4d.hex_2c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_BoundaryVanishingPullback
import Definitions.hex_25.hex_0e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_OpenClosedSequences
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHilbertSchmidtOfFiniteDimensional
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_eb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EquivContra
import Definitions.hex_f5.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantCosetInd
import Definitions.hex_fc.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmIndCoinvariants
import Definitions.hex_64.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DeterminedOnOpenStratum
import Definitions.hex_d1.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InvTransposeInvTranspose
import Theorems.hex_11.hex_b4.Thm_GlobalTheory_LocalThetaGL_tensorInd_apply
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ac.hex_16.Thm_GlobalTheory_SmGL_MultiIrr_eq_zero_of_ev
import Theorems.hex_78.hex_31.Thm_GlobalTheory_SmGL_MultiIrr_exists_tensor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.OpTrace Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.LocalThetaGL
variable {H V W U Y Γ : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Y] [Module ℂ Y] {P : Subgroup H}
namespace GlobalTheory.LocalThetaGL
theorem _root_.solution (σ : Representation ℂ P W) {K : Set H} (hK : IsCompact K)
    (hPK : ∀ x, ∃ p : P, ∃ w ∈ K, x = p * w) : Function.Bijective (tensorInd (V := V) σ) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun t ht => MultiIrr.eq_zero_of_ev σ t fun x => ?_, fun f => ?_⟩
  · rw [← tensorInd_apply, ht]; rfl
  · obtain ⟨t, ht⟩ := MultiIrr.exists_tensor σ hK hPK f.1.1 f.1.2 (MultiIrr.eventually_of_smooth f)
    exact ⟨t, Subtype.ext (Subtype.ext (funext fun x => (tensorInd_apply σ t x).trans (ht x)))⟩
end GlobalTheory.LocalThetaGL
