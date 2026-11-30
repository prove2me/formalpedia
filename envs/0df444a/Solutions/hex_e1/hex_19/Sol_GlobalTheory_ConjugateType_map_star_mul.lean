-- Prove2me | solution 1 for GlobalTheory.ConjugateType.map_star_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:59:34.844087+00:00
-- url     : https://prove2.me/submissions/d03ba65b-186f-402c-8a2f-b2063c396efe

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_37.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateUnitaryKTypeSameWeight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix GlobalTheory.CompactHowe
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ConjugateType
namespace GlobalTheory.ConjugateType
theorem _root_.solution {k : ℕ} (a b : Matrix (Fin k) (Fin k) ℂ) :
    (a * b).map star = a.map star * b.map star :=
  Matrix.map_mul (f := starRingEnd ℂ)
end GlobalTheory.ConjugateType
