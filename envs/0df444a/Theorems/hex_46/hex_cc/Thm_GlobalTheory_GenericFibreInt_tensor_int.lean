-- Prove2me | Theorems.hex_46.hex_cc.Thm_GlobalTheory_GenericFibreInt_tensor_int
-- name    : GlobalTheory.GenericFibreInt.tensor_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:14:03.532908+00:00
-- url     : https://prove2.me/theorems/46cc4ac2-af72-510f-add2-0a525f7a5f07
-- title:
--   Generic Fibre Int: tensor int
-- statement:
--   The Generic Fibre Int construction uses the tensor int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralMultipleExtension.lean#L33-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralMultipleExtension.lean#L33-L47

import Mathlib
import Definitions.hex_0b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRef
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_52.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralMultipleExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts
open scoped TensorProduct
open GlobalTheory GlobalTheory.GenericFibreInt

theorem GlobalTheory.GenericFibreInt.tensor_int (F A : Type) [Field F] [NumberField F] [CommRing A] [Algebra (𝓞 F) A]
    (t : A ⊗[𝓞 F] F) : ∃ N : ℕ, N ≠ 0 ∧ ∃ a : A, N • t = a ⊗ₜ[𝓞 F] (1 : F) := by sorry
