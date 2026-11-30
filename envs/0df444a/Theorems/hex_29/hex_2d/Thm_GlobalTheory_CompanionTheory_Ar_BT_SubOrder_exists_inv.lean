-- Prove2me | Theorems.hex_29.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_BT_SubOrder_exists_inv
-- name    : GlobalTheory.CompanionTheory.Ar.BT.SubOrder.exists_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:43:10.248205+00:00
-- url     : https://prove2.me/theorems/292d6b9b-ba01-553c-bc6b-04a1941f527c
-- title:
--   Sub Order: exists inv
-- statement:
--   The Sub Order construction uses the exists inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteOpenHopfOrder.lean#L217-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteOpenHopfOrder.lean#L217-L244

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
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
variable {Γ : QFGroup R T} {U : Γ.G.left.Opens} {hU : IsAffineOpen U}
variable [Algebra R Γ(Γ.G.left, U)]
  (hρ : hU.fromSpec ≫ Γ.G.hom = Spec.map (CommRingCat.ofHom (algebraMap R Γ(Γ.G.left, U))))
include hρ

theorem GlobalTheory.CompanionTheory.Ar.BT.SubOrder.exists_inv (hF : Γ.IsFinOpenSub U) (s : Γ(Γ.G.left, U)) :
    ∃ c : Γ(Γ.G.left, U), ∀ (a : T) (ha : ⊤ ≤ (Γ.pt a).left ⁻¹ᵁ U) (ha' : ⊤ ≤ (Γ.pt a⁻¹).left ⁻¹ᵁ U),
      valAt (Γ.pt a⁻¹).left U ha' s = valAlg hρ a ha c := by sorry
