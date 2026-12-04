-- Prove2me | solution 1 for GlobalTheory.CentralLine.piInf_Z
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:06:02.946429+00:00
-- url     : https://prove2.me/submissions/8e701482-045c-4700-8b36-4e031bf57bab

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_17.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DblCol
import Definitions.hex_f2.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCentralCircleOneParameterUnitaryRealPlace
import Theorems.hex_ed.hex_53.Thm_GlobalTheory_CentralLine_mk_fst
import Theorems.hex_7c.hex_86.Thm_GlobalTheory_CentralLine_piInf_tmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.RealLift.Dbl
noncomputable section
open GlobalTheory GlobalTheory.CentralLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.CentralLine
theorem _root_.solution {w : InfinitePlace F} (τ : EmbOver E w) (hw : w.IsReal) (i₀ : {w : InfinitePlace F // w.IsReal})
    (c : ℝ) (θ : E) (t : ℝ) :
    piInf τ (Z E i₀ c θ t) = (Function.update (1 : {w : InfinitePlace F // w.IsReal} → ℝ) i₀ (Real.cos t) ⟨w, hw⟩ : ℂ) +
      (Function.update (0 : {w : InfinitePlace F // w.IsReal} → ℝ) i₀ (Real.sin t / c) ⟨w, hw⟩ : ℂ) * τ.1 θ := by
  rw [Z, map_add, piInf_tmul τ hw, piInf_tmul τ hw, aF, bF, mk_fst, mk_fst, map_one, mul_one]
end GlobalTheory.CentralLine
