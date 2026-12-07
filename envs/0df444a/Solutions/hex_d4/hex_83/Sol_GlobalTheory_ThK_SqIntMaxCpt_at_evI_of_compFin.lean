-- Prove2me | solution 1 for GlobalTheory.ThK.SqIntMaxCpt.at_evI_of_compFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:59:15.792564+00:00
-- url     : https://prove2.me/submissions/64b2abab-88a4-4b03-91cd-2bfc252042bf

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_5b.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactOfSkewHermitianTwist
import Theorems.hex_f7.hex_be.Thm_GlobalTheory_Doubling_adele_ext
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_d9.hex_d8.Thm_GlobalTheory_PlaceIdem_adele_ext
import Theorems.hex_d3.hex_19.Thm_GlobalTheory_SplitScalar_adele_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SqIntMaxCpt
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped Matrix TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThK.SqIntMaxCpt
theorem _root_.solution {z : AE F E} (h : ∀ v, compFin F E v z = 0) : At (evI F) z := by
  intro u hu
  have h1 : u.1 = 0 := (InfiniteAdeleRing.ringEquiv_mixedSpace F).injective (by rw [map_zero]; exact hu)
  refine GlobalTheory.Doubling.adele_ext (fun w => ?_) fun v => ?_
  · rw [Algebra.smul_def, map_mul, map_zero]
    refine mul_eq_zero_of_left ?_ _
    change evInf F w u ⊗ₜ[F] (1 : E) = 0
    rw [show evInf F w u = 0 from congrFun h1 w, TensorProduct.zero_tmul]
  · rw [Algebra.smul_def, map_mul, h, mul_zero, map_zero]
end GlobalTheory.ThK.SqIntMaxCpt
