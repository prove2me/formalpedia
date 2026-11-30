-- Prove2me | solution 1 for GlobalTheory.HermitianFormLinearity.hform_span_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:56:21.436742+00:00
-- url     : https://prove2.me/submissions/4028f31d-4853-44d4-acc4-343a202a097b

import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrgCountableField
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_7e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HformSpanEqZero
import Theorems.hex_b8.hex_e7.Thm_GlobalTheory_HermitianFormLinearity_hform_add_left
import Theorems.hex_86.hex_c8.Thm_GlobalTheory_HermitianFormLinearity_hform_add_right
import Theorems.hex_5d.hex_d4.Thm_GlobalTheory_HermitianFormLinearity_hform_smul_left
import Theorems.hex_c7.hex_0e.Thm_GlobalTheory_HermitianFormLinearity_hform_smul_right
import Theorems.hex_3f.hex_cc.Thm_GlobalTheory_HermitianFormLinearity_hform_zero_left
import Theorems.hex_4a.hex_f7.Thm_GlobalTheory_HermitianFormLinearity_hform_zero_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HermitianFormLinearity
open NumberField
variable {E : Type} [Field E] [StarRing E] {n : ℕ}
namespace GlobalTheory.HermitianFormLinearity
theorem _root_.solution (J : Matrix (Fin n) (Fin n) E) (S : Set (Fin n → E))
    (hS : ∀ y ∈ S, ∀ z ∈ S, Formalism.UG.hform (starRingEnd E) J y z = 0) :
    ∀ x ∈ Submodule.span E S, ∀ y ∈ Submodule.span E S,
      Formalism.UG.hform (starRingEnd E) J x y = 0 := by
  have h1 : ∀ x ∈ S, ∀ y ∈ Submodule.span E S, Formalism.UG.hform (starRingEnd E) J x y = 0 := by
    intro x hx y hy
    induction hy using Submodule.span_induction with
    | mem z hz => exact hS x hx z hz
    | zero => exact hform_zero_right J x
    | add a b _ _ ha hb => rw [hform_add_right, ha, hb, add_zero]
    | smul c a _ ha => rw [hform_smul_right, ha, mul_zero]
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem z hz => exact h1 z hz y hy
  | zero => exact hform_zero_left J y
  | add a b _ _ ha hb => rw [hform_add_left, ha, hb, add_zero]
  | smul c a _ ha => rw [hform_smul_left, ha, mul_zero]
end GlobalTheory.HermitianFormLinearity
