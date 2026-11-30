-- Prove2me | Theorems.hex_09.hex_69.Thm_GlobalTheory_TraitDataIntrinsic_isProper_of_range
-- name    : GlobalTheory.TraitDataIntrinsic.isProper_of_range
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:13:57.189266+00:00
-- url     : https://prove2.me/theorems/09698063-45f9-44e3-ae32-52339a2cc9ca
-- title:
--   Trait Data Intrinsic: is Proper of range
-- statement:
--   The Trait Data Intrinsic construction uses the is Proper of range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/DataAtTraitsOfTraitData.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/DataAtTraitsOfTraitData.lean#L36-L44

import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_73.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_LocalFramePowerSections
import Definitions.hex_4f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ValuationExtension
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_96.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DataAtTraitsOfTraitData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TraitDataIntrinsic
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β)

theorem GlobalTheory.TraitDataIntrinsic.isProper_of_range {X S X' S' : Scheme.{0}} {p : X ⟶ S} {p' : X' ⟶ S'} {χ : S' ⟶ S} {F : X' ⟶ X}
    (h : IsPullback F p' p χ) (U : S.Opens) [IsProper (p ∣_ U)] (hU : Set.range χ ⊆ U) : IsProper p' := by sorry
