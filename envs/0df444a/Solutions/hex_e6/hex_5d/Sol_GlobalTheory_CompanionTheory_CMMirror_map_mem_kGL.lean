-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CMMirror.map_mem_kGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:29:31.634345+00:00
-- url     : https://prove2.me/submissions/7ae1c643-d7fb-40f9-baa3-d4608a1b69e0

import Mathlib
import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Definitions.hex_bc.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantMultiplierMirabolic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CMMirror
open Matrix PositivityTheory.RgEis
open scoped NumberField.AdeleRing
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.CMMirror
theorem _root_.solution (σ : E →ₐ[F] E) (χ : Chr F E) (κ : GL ι (AE F E)) (h : κ ∈ (adCM σ χ).kGL ι) :
    mpp F E ι κ ∈ (adStd E).kGL ι := by
  refine ⟨fun r c => ⟨?_, ?_⟩, fun w => ?_⟩
  · rw [Matrix.GeneralLinearGroup.map_apply]; exact (h.1 r c).1
  · rw [← map_inv, Matrix.GeneralLinearGroup.map_apply]; exact (h.1 r c).2
  · exact h.2 w
end GlobalTheory.CompanionTheory.CMMirror
