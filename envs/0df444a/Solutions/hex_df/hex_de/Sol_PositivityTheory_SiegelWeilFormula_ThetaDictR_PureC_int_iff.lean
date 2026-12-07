-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.ThetaDictR.PureC.int_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:42:12.600249+00:00
-- url     : https://prove2.me/submissions/cf292f54-391d-4d43-86a3-120ddf792ed8

import Definitions.hex_93.hex_06.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaPlaces_BasisReprMap
import Definitions.hex_c8.hex_03.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaPlaces_CmbVCrdV
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_0f.hex_ba.Thm_PositivityTheory_SiegelWeilFormula_ThetaDictR_PureA_ev_matmul_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix HeckeCharacterZeroLocus.SiegelWeilU
open NumberField IsDedekindDomain Filter
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.ThetaDictR PositivityTheory.SiegelWeilFormula.ThetaDictR.PureC
open PositivityTheory.SiegelWeilFormula.ThetaDictR.PureA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (bs : Module.Basis (Fin 2) F E) {m n : ℕ} (u : GL (Fin n) (HeckeCharacterZeroLocus.SiegelWeilU.AF F ⊗[F] E))
  (v : HeightOneSpectrum (𝓞 F))
namespace PositivityTheory.SiegelWeilFormula.ThetaDictR.PureC
theorem _root_.solution : ∀ᶠ v in cofinite, ∀ Y : Fin n → Fin m → HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E,
    (∀ k, crdV bs v (toMxV v Y * Av u v) k ∈ (v : HeightOneSpectrum (𝓞 F)).adicCompletionIntegers F) ↔
      Y ∈ HeckeCharacterZeroLocus.SiegelWeilU.latV bs v := by
  filter_upwards [ev_matmul_int bs ((u⁻¹ : GL (Fin n) (HeckeCharacterZeroLocus.SiegelWeilU.AF F ⊗[F] E)).1)ᵀ,
    ev_matmul_int bs (u.1)ᵀ] with v h1 h2
  intro Y
  have e1 : (∀ k, crdV bs v (toMxV v Y * Av u v) k ∈ (v : HeightOneSpectrum (𝓞 F)).adicCompletionIntegers F) ↔
      IntM bs v (toMxV v Y * Av u v) := ⟨fun h i j kk => h (i, j, kk), fun h k => h k.1 k.2.1 k.2.2⟩
  have e2 : Y ∈ HeckeCharacterZeroLocus.SiegelWeilU.latV bs v ↔ IntM bs v (toMxV v Y) := ⟨fun h i j kk => h j i kk, fun h a i kk => h i a kk⟩
  rw [e1, e2]
  constructor
  · intro h
    have := h2 _ _ h
    rwa [Matrix.mul_assoc, ← Bv, Av_mul_Bv, Matrix.mul_one] at this
  · intro h
    exact h1 _ _ h
end PositivityTheory.SiegelWeilFormula.ThetaDictR.PureC
