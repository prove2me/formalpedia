-- Prove2me | solution 1 for GlobalTheory.SplitLift.matrix_prod_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:43:43.674898+00:00
-- url     : https://prove2.me/submissions/6453d312-0de2-47af-8842-e0238c98da18

import Mathlib
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.Aut IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SplitLift
open GlobalTheory.InertUmax
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L
namespace GlobalTheory.SplitLift
theorem _root_.solution {n : ℕ} {R₁ R₂ R₃ : Type*} (A B : Matrix (Fin n) (Fin n) (R₁ × R₂ × R₃))
    (h₁ : A.map Prod.fst = B.map Prod.fst) (h₂ : A.map (fun q => q.2.1) = B.map (fun q => q.2.1))
    (h₃ : A.map (fun q => q.2.2) = B.map (fun q => q.2.2)) : A = B := by
  refine Matrix.ext fun i j => ?_
  exact Prod.ext (congrFun (congrFun h₁ i) j)
    (Prod.ext (congrFun (congrFun h₂ i) j) (congrFun (congrFun h₃ i) j))
end GlobalTheory.SplitLift
