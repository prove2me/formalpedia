-- Prove2me | solution 1 for P2M_GlobalTheory_SplitLift_conj___8d7cca05471b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:08:52.912688+00:00
-- url     : https://prove2.me/submissions/595fd6a8-35f9-4d05-8e28-da030368257b

import Mathlib
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Theorems.hex_30.hex_e6.Thm_P2M_GlobalTheory_SplitLift_conj__s_8b40278fe178
import Theorems.hex_7b.hex_33.Thm_GlobalTheory_SplitLift_conj_Ep
import Theorems.hex_ed.hex_24.Thm_GlobalTheory_SplitLift_conj_Em
import Theorems.hex_0a.hex_48.Thm_P2M_GlobalTheory_SplitLift___apply_989814e6849e
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution (s : SplitPlace L) (δ : L) (d : L⁺) (hd : δ * δ = algebraMap L⁺ L d) (hr : s.i δ ≠ 0)
    (hδ : IsCMField.complexConj L δ = -δ)
    (q : s.v.adicCompletion L⁺ × s.v.adicCompletion L⁺ × AL L) :
    conjAL L (θ s δ d hd hr q) = θ s δ d hd hr (q.2.1, q.1, conjAL L q.2.2) := by
  rw [θ_apply, θ_apply, map_add, map_add, map_mul, map_mul, map_mul, map_sub, map_one,
    conj_Ep s δ hδ, conj_Em s δ hδ, conj_ιs, conj_ιs, conj_ιs]
  ring
end GlobalTheory.SplitLift
