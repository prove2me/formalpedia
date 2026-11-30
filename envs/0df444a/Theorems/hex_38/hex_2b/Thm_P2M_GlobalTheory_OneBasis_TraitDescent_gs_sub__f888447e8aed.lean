-- Prove2me | Theorems.hex_38.hex_2b.Thm_P2M_GlobalTheory_OneBasis_TraitDescent_gs_sub__f888447e8aed
-- name    : P2M_GlobalTheory_OneBasis_TraitDescent_gs_sub__f888447e8aed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:12:49.962122+00:00
-- url     : https://prove2.me/theorems/382ba0bb-5abe-5e29-9ae3-acd3b5f38263
-- title:
--   P2 M Global Theory One Basis Trait Descent gs sub  f888447e8aed: P2 M Global Theory One Basis Trait Descent gs sub  f888447e8aed
-- statement:
--   The P2 M Global Theory One Basis Trait Descent gs sub  f888447e8aed construction uses the P2 M Global Theory One Basis Trait Descent gs sub  f888447e8aed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TraitSectionBasisDescendsFiniteDvrExtension.lean#L103-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TraitSectionBasisDescendsFiniteDvrExtension.lean#L103-L104

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_0b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMoveMap
import Definitions.hex_3d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TraitSectionBasisDescendsFiniteDvrExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.TraitDescent
open GlobalTheory.FieldBaseChange GlobalTheory.ThetaSpecialise TopologicalSpace
variable {S F : Type} [CommRing S] [CommRing F] {fS : S →+* F} {X Y Y' : Scheme.{0}}
  {π : Y ⟶ Spec (CommRingCat.of S)} {π' : Y' ⟶ Spec (CommRingCat.of F)} {p : Y' ⟶ Y}
  (H : IsPullback p π' π (Spec.map (CommRingCat.ofHom fS))) {n : ℕ} (c : Fin n → F)

theorem P2M_GlobalTheory_OneBasis_TraitDescent_gs_sub__f888447e8aed {Z : Scheme.{0}} (r : Z ⟶ Y) (z : Z) (U : Y.Opens) (h : r z ∈ U) (a b : Γ(Y, U)) :
    gs r z U (a - b) = gs r z U a - gs r z U b := by sorry

alias «GlobalTheory».«OneBasis».«TraitDescent».«gs_sub'» := P2M_GlobalTheory_OneBasis_TraitDescent_gs_sub__f888447e8aed
