-- Prove2me | Theorems.hex_3d.hex_8e.Thm_P2M_GlobalTheory_Ex_UnitVal_valF_res__a6e5273a5cfd
-- name    : P2M_GlobalTheory_Ex_UnitVal_valF_res__a6e5273a5cfd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:12:03.48694+00:00
-- url     : https://prove2.me/theorems/3d8ed2b2-c51a-5b9e-bb87-abb70849b776
-- title:
--   P2 M Global Theory Ex Unit Val val F res  a6e5273a5cfd: P2 M Global Theory Ex Unit Val val F res  a6e5273a5cfd
-- statement:
--   The P2 M Global Theory Ex Unit Val val F res  a6e5273a5cfd construction uses the P2 M Global Theory Ex Unit Val val F res  a6e5273a5cfd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IntegralGaugeValuesAreValuationUnits.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IntegralGaugeValuesAreValuationUnits.lean#L21-L25

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_de.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IntegralGaugeValuesAreValuationUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.UnitVal
variable {C : Type} [Field C] {X Y : Scheme.{0}}

theorem P2M_GlobalTheory_Ex_UnitVal_valF_res__a6e5273a5cfd {F : Type} [Field F] {x : Sp F ⟶ X} {U V : X.Opens} (e : V ≤ U)
    (h : ⊤ ≤ x ⁻¹ᵁ V) (a : Γ(X, U)) : valF x V ((X.presheaf.map (homOfLE e).op).hom a) = valF x U a := by sorry

alias «GlobalTheory».«Ex».«UnitVal».«valF_res'» := P2M_GlobalTheory_Ex_UnitVal_valF_res__a6e5273a5cfd
