-- Prove2me | Theorems.hex_2e.hex_ec.Thm_GlobalTheory_Pinch_sum_apply
-- name    : GlobalTheory.Pinch.sum_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:50:47.797658+00:00
-- url     : https://prove2.me/theorems/2eec365f-1141-570d-a56f-4a6aa498bfb4
-- title:
--   Pinch: sum apply
-- statement:
--   The Pinch construction uses the sum apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrivSqZeroExtPinchExistsExtendBasicOpen.lean#L93-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrivSqZeroExtPinchExistsExtendBasicOpen.lean#L93-L97

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_35.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HopfLaurent
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactZeroSec
import Definitions.hex_cc.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapFstSurjective
import Definitions.hex_b1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationPreservesRingPullbackSquareStatement
import Definitions.hex_5f.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivSqZeroExtPinchExistsExtendBasicOpen
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh GlobalTheory.AbTan
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Pinch
open TopologicalSpace
variable {R : Type} [CommRing R] {B M : Type} [CommRing B] [Algebra R B] [AddCommGroup M] [Module B M]
  [Module Bᵐᵒᵖ M] [IsCentralScalar B M] [Module R M] [IsScalarTower R B M] [Module Rᵐᵒᵖ M]
  [IsCentralScalar R M] {β : TrivSqZeroExt R M →+* TrivSqZeroExt B M}

theorem GlobalTheory.Pinch.sum_apply (hβ : IsSum β (algebraMap R B) id) (a : TrivSqZeroExt R M) :
    β a = TrivSqZeroExt.inl (algebraMap R B a.fst) + TrivSqZeroExt.inr a.snd := by sorry
