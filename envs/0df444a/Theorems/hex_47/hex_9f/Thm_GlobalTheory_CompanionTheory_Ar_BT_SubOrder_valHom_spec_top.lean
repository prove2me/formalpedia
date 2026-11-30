-- Prove2me | Theorems.hex_47.hex_9f.Thm_GlobalTheory_CompanionTheory_Ar_BT_SubOrder_valHom_spec_top
-- name    : GlobalTheory.CompanionTheory.Ar.BT.SubOrder.valHom_spec_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:43:09.560438+00:00
-- url     : https://prove2.me/theorems/479fc6d9-83f1-55a3-b9de-0e7edcd06365
-- title:
--   Sub Order: val Hom spec top
-- statement:
--   The Sub Order construction uses the val Hom spec top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteOpenHopfOrder.lean#L260-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteOpenHopfOrder.lean#L260-L272

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_28.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorRegularStatement
import Definitions.hex_cb.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionIffSectionStatement
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionEqZeroOfValuesStatement
import Definitions.hex_5b.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteOpenHopfOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GroundTheory.PAdicHodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.SubOrder

theorem GlobalTheory.CompanionTheory.Ar.BT.SubOrder.valHom_spec_top {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B)
    (h : ⊤ ≤ (Spec.map (CommRingCat.ofHom ψ)) ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens)) (r : A) :
    valHom (Spec.map (CommRingCat.ofHom ψ)) ⊤ h ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom r) = ψ r := by sorry
