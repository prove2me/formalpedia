-- Prove2me | solution 1 for GroundTheory.Global.apply_eq_neg_of_isConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:00:09.152838+00:00
-- url     : https://prove2.me/submissions/4c5039ea-3cdb-453f-a58b-06d465c7f5ee

import Mathlib
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_0c.hex_b8.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlacesQuadratic
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_b4.hex_58.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlaces
import Theorems.hex_77.hex_ab.Thm_GroundTheory_Global_conj_eq_neg_of_sq_eq_neg_one
import Theorems.hex_b3.hex_7c.Thm_GroundTheory_Global_isConj_iff_forall


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IntermediateField
  GroundTheory.LocalField.Abstract IdeleGroup
open scoped GroundTheory.LocalField.Abstract ComplexConjugate NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {F k : Type*} [Field F] [Field k] [Algebra k F]
namespace GroundTheory.Global
theorem _root_.solution {φ : F →+* ℂ} {σ : F ≃ₐ[k] F} (h : ComplexEmbedding.IsConj φ σ)
    {i : F} (hi : i * i = -1) : σ i = -i := by
  apply φ.injective
  rw [isConj_iff_forall.1 h, map_neg, ← starRingEnd_apply]
  exact conj_eq_neg_of_sq_eq_neg_one (by rw [sq, ← map_mul, hi, map_neg, map_one])
end GroundTheory.Global
