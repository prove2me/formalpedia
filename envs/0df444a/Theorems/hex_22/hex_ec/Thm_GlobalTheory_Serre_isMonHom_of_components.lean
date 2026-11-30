-- Prove2me | Theorems.hex_22.hex_ec.Thm_GlobalTheory_Serre_isMonHom_of_components
-- name    : GlobalTheory.Serre.isMonHom_of_components
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:34:15.659492+00:00
-- url     : https://prove2.me/theorems/22ecb9f6-3f45-40f3-9f26-dbfc65dccf8e
-- title:
--   Serre: is Mon Hom of components
-- statement:
--   The Serre construction uses the is Mon Hom of components property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMonHomOfComponentsIntoGroupSchemeProduct.lean#L10-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMonHomOfComponentsIntoGroupSchemeProduct.lean#L10-L27

import Mathlib
import Definitions.hex_6e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomProdPow
import Definitions.hex_c4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomOfComponentsIntoGroupSchemeProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc GlobalTheory.ActFin
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.Serre

theorem GlobalTheory.Serre.isMonHom_of_components : ∀ (T : Scheme.{0}) (A' B' C : Over T) [GrpObj A'] [GrpObj B'] [GrpObj C] (r : ℕ) (pr' : Fin r → (B' ⟶ A')), (∀ u, IsMonHom (pr' u)) → (∀ (X : Over T) (y : Fin r → (X ⟶ A')), ∃! x : X ⟶ B', ∀ u, x ≫ pr' u = y u) → ∀ Φ : C ⟶ B', (∀ u, IsMonHom (Φ ≫ pr' u)) → IsMonHom Φ := by sorry
