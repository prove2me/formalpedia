-- Prove2me | Theorems.hex_20.hex_4e.Thm_GlobalTheory_AffinePreimageFibre_isPullback_comp_mono
-- name    : GlobalTheory.AffinePreimageFibre.isPullback_comp_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:28:57.839684+00:00
-- url     : https://prove2.me/theorems/204e159f-7327-5f0c-a4c9-55428e4fa8e5
-- title:
--   Affine Preimage Fibre: is Pullback comp mono
-- statement:
--   The Affine Preimage Fibre construction uses the is Pullback comp mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAffineOpenPreimageQuotientFibre.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAffineOpenPreimageQuotientFibre.lean#L11-L20

import Mathlib
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_6b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechGluingOfKodairaSpencerRelation
import Definitions.hex_54.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateUnique
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_94.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageQuotientFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LogKS Formalism.L2.Pj
open GlobalTheory GlobalTheory.AffinePreimageFibre

theorem GlobalTheory.AffinePreimageFibre.isPullback_comp_mono {C : Type*} [Category C] {A B T : C} (f : A ⟶ B) (c : B ⟶ T) [Mono c] :
    IsPullback f (𝟙 A) c (f ≫ c) := by sorry
