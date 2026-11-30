-- Prove2me | solution 1 for GlobalTheory.HilbTensorRep.inner_inv_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:54:47.525001+00:00
-- url     : https://prove2.me/submissions/62373f1c-d3f5-4ad3-8a87-e520763feaa6

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_4b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalar
import Definitions.hex_46.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommutantScalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.HilbTensorRep
variable {ι : Type} [Fintype ι] {H : ι → Type} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
  {tens : (∀ i, H i) → Hs}
variable [DecidableEq ι]
variable {G : ι → Type} [∀ i, Group (G i)] {π : ∀ i, G i →* (H i →L[ℂ] H i)}
  {σs : (∀ i, G i) → (Hs →L[ℂ] Hs)}
omit [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.HilbTensorRep
theorem _root_.solution (hn : ∀ i g a, ‖π i g a‖ = ‖a‖) (i : ι) (g : G i) (a b : H i) :
    ⟪b, π i g⁻¹ a⟫_ℂ = ⟪π i g b, a⟫_ℂ := by
  have hpres : ∀ x y : H i, ⟪π i g x, π i g y⟫_ℂ = ⟪x, y⟫_ℂ :=
    (LinearMap.norm_map_iff_inner_map_map (π i g)).mp (hn i g)
  have hinv : π i g (π i g⁻¹ a) = a := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
      one_apply_eq_self]
  rw [← hpres b (π i g⁻¹ a), hinv]
end GlobalTheory.HilbTensorRep
