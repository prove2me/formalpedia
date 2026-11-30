-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.vg_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:18:38.731653+00:00
-- url     : https://prove2.me/submissions/fbe5cbb5-5543-449d-a6b8-96c44f1d0aca

import Definitions.hex_c5.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ColumnWordReductionOfFour
import Definitions.hex_9e.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ValuationLambdaFieldProperties
import Theorems.hex_7f.hex_58.Thm_Formalism_MainNotions_SelectionLemmas_Pf_valuation_lambda_field_properties

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable (D : Formalism.BasicNotions.D7) (hV : Formalism.MainNotions.CovariantDegrees.ValuationsAdditive D) {R : Type} [Field R] {n : ℕ} [NeZero n] (S : Set ℤ)
include hV
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution {a b : ℤ} {P Q : MvPolynomial (ℤ × Fin n) R} (hP : (a : WithTop ℤ) ≤ valS LZ S P)
    (hQ : (b : WithTop ℤ) ≤ valS LZ S Q) : ((a + b : ℤ) : WithTop ℤ) ≤ valS LZ S (P * Q) := by
  rw [(valuation_lambda_field_properties D hV R ℤ n LZ S P Q).1, WithTop.coe_add]; exact add_le_add hP hQ
end Formalism.MainNotions.SelectionLemmas.Pf
