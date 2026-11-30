-- Prove2me | Theorems.hex_45.hex_b0.Thm_LateralTheory_E_AlexanderWhitneyCupPullbackNaturality_units_map_comp
-- name    : LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.units_map_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:46:16.653114+00:00
-- url     : https://prove2.me/theorems/45b05e60-55a7-58b1-9082-ec09286c57bb
-- title:
--   Alexander Whitney Cup Pullback Naturality: units map comp
-- statement:
--   The Alexander Whitney Cup Pullback Naturality construction uses the units map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IsChernClassCocycle.lean#L71-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IsChernClassCocycle.lean#L71-L76

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_6d.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_IsChernClassCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.AlexanderWhitneyCupPullbackNaturality

theorem LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.units_map_comp {Y X U : Scheme.{0}} (x : U ⟶ Y) (f : Y ⟶ X) (u : (Γ(X, ⊤))ˣ) :
    Units.map (x ≫ f).appTop.hom.toMonoidHom u = Units.map x.appTop.hom.toMonoidHom (Units.map f.appTop.hom.toMonoidHom u) := by sorry
