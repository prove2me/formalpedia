-- Prove2me | solution 1 for GlobalTheory.T.schrodinger_orthogonality_relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:42:51.534647+00:00
-- url     : https://prove2.me/submissions/90350701-6d2b-4645-b006-582730c02273

import Mathlib
import Definitions.hex_d2.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerOrthogonalityRelation
import Mathlib
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_2f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerOrthogonalityRelationStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_cf.hex_ae.Thm_GlobalTheory_MoyalPointwise_moyal_pointwise


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.RealWeil
open scoped SchwartzMap
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (f g g' : Sch (Fin n)) (x : EuclideanSpace ℝ (Fin n)),
    ∫ w : Fin n ⊕ Fin n → ℝ, starRingEnd ℂ (∫ t, rhoFun w ⇑g t * starRingEnd ℂ (g' t)) * rhoFun w ⇑f x =
      (∫ t, f t * starRingEnd ℂ (g t)) * g' x := by
  first | exact @GlobalTheory.MoyalPointwise.moyal_pointwise | exact GlobalTheory.MoyalPointwise.moyal_pointwise | (intros; apply GlobalTheory.MoyalPointwise.moyal_pointwise <;> assumption)
end _root_.GlobalTheory.T
