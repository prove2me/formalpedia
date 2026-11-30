-- Prove2me | Theorems.hex_25.hex_e4.Thm_QEC_Coding_AlgebraicGeometry_schemeDifferentialRestrictionImageSectionIsoTo_globalRestriction
-- name    : QEC.Coding.AlgebraicGeometry.schemeDifferentialRestrictionImageSectionIsoTo_globalRestriction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T18:05:41.632279+00:00
-- url     : https://prove2.me/theorems/25e4f95f-50b1-4e12-be89-b01121fbe037
-- title:
--   Algebraic Geometry: scheme Differential Restriction Image Section Iso To global Restriction
-- statement:
--   The Algebraic Geometry construction uses the scheme Differential Restriction Image Section Iso To global Restriction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Differentials/SchemeRestrictionCoherence.lean#L168-L179
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Differentials/SchemeRestrictionCoherence.lean#L168-L179

import Definitions.hex_00.hex_f2.Def_QEC_Coding_AlgebraicGeometry_Differentials_SchemeSectionRestriction
import Definitions.hex_38.hex_b2.Def_QEC_Coding_AlgebraicGeometry_Differentials_SchemeRestrictionCoherence
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry
open CategoryTheory _root_.AlgebraicGeometry Opposite
open scoped _root_.AlgebraicGeometry
noncomputable section
universe u
variable {Y X Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
variable [IsOpenImmersion f] [IsOpenImmersion g]
variable (k : CommRingCat.{u}) (c : k ⟶ Γ(X, ⊤))
local notation "cY" => schemeRestrictionConstantMap f k c
local notation "cZ" => schemeRestrictionConstantMap g k cY
local notation "OmegaX" => schemeDifferentialSheaf X k c
local notation "OmegaY" => schemeDifferentialSheaf Y k cY
local notation "OmegaZ" => schemeDifferentialSheaf Z k cZ
variable (d : k ⟶ Γ(Y, ⊤)) (e : k ⟶ Γ(Z, ⊤))
variable (hf : schemeRestrictionConstantMap f k c = d)
variable (hg : schemeRestrictionConstantMap g k d = e)

theorem QEC.Coding.AlgebraicGeometry.schemeDifferentialRestrictionImageSectionIsoTo_globalRestriction
    (s : Γ(schemeDifferentialSheaf Y k d, ⊤)) :
    (schemeDifferentialRestrictionImageSectionIsoTo (g ≫ f) k c e
      (schemeRestrictionConstantMap_comp_to f g k c d e hf hg) ⊤).hom
        (schemeDifferentialGlobalRestrictionTo g k d e hg s) =
    (OmegaX).presheaf.map (eqToHom (Scheme.Hom.comp_image g f ⊤)).op
      ((OmegaX).presheaf.map
        (f.opensFunctor.map (homOfLE le_top : g ''ᵁ ⊤ ⟶ ⊤)).op
          ((schemeDifferentialRestrictionImageSectionIsoTo f k c d hf ⊤).hom s)) := by sorry
