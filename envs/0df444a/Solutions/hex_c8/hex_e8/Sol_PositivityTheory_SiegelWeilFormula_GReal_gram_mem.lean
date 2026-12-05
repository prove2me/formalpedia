-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.GReal.gram_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:37:10.840233+00:00
-- url     : https://prove2.me/submissions/cd730c0a-c3ba-4c3f-92fe-6ab7de0507fa

import Definitions.hex_da.hex_fb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_TraceReOfHerm
import Definitions.hex_ba.hex_a4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_GramPreimageBox
import Theorems.hex_33.hex_03.Thm_PositivityTheory_SiegelWeilFormula_GReal_gramX_isHerm
import Theorems.hex_d1.hex_65.Thm_PositivityTheory_SiegelWeilFormula_GReal_map_gramR_crd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.GReal
open HeckeCharacterZeroLocus.SiegelWeilU NumberField MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula.Gen
open scoped TensorProduct Matrix NNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (σ : E →ₐ[F] E) (ψ : AddChar (AF F) ℂ) {ι : Type} [Fintype ι]
    (θ : ι → (Ainf F ⊗[F] E →+* ℂ)) (l : ι → ℝ) (hP : IsPlaces σ ψ θ l) {M n : ℕ} (J : Matrix (Fin M) (Fin M) E)
    (ε : ι → Fin M → Bool) (fr : ι → GL (Fin M) ℂ) (hfr : IsFrames J θ ε fr) (g : ι → GL (Fin n) ℂ)
    (Y : Fin n → Fin M → Ainf F ⊗[F] E) : gramR (Ainf F) σ J Y ∈ HermR (Ainf F) σ n := by
  intro a b
  apply hP.bij.injective
  funext i
  show θ i (sigR _ σ (gramR (Ainf F) σ J Y b a)) = θ i (gramR (Ainf F) σ J Y a b)
  rw [hP.conj]
  have h := map_gramR_crd σ ψ θ l hP J ε fr hfr g Y i
  have hh : ((gramR (Ainf F) σ J Y).map (θ i)).IsHermitian := by
    rw [h]; exact Matrix.isHermitian_conjTranspose_mul_mul _ (gramX_isHerm _ _)
  have := congrFun (congrFun hh a) b
  simpa [Matrix.conjTranspose_apply] using this
