-- Prove2me | Theorems.hex_09.hex_12.Thm_P2M_GlobalTheory_Ex_UnitNorm_valF_res__f131a48669c8
-- name    : P2M_GlobalTheory_Ex_UnitNorm_valF_res__f131a48669c8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:11:58.75167+00:00
-- url     : https://prove2.me/theorems/0912bfed-8e8d-53a7-8686-cea6c2b2186b
-- title:
--   P2 M Global Theory Ex Unit Norm val F res  f131a48669c8: P2 M Global Theory Ex Unit Norm val F res  f131a48669c8
-- statement:
--   The P2 M Global Theory Ex Unit Norm val F res  f131a48669c8 construction uses the P2 M Global Theory Ex Unit Norm val F res  f131a48669c8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NormValFUnit.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NormValFUnit.lean#L22-L26

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_8b.hex_56.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcVarZpowInjective
import Definitions.hex_1b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormValFUnit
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
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.UnitNorm
variable {C : Type} [NormedField C] {X Y : Scheme.{0}}

theorem P2M_GlobalTheory_Ex_UnitNorm_valF_res__f131a48669c8 {F : Type} [Field F] {x : Sp F ⟶ X} {U V : X.Opens} (e : V ≤ U)
    (h : ⊤ ≤ x ⁻¹ᵁ V) (a : Γ(X, U)) : valF x V ((X.presheaf.map (homOfLE e).op).hom a) = valF x U a := by sorry

alias «GlobalTheory».«Ex».«UnitNorm».«valF_res'» := P2M_GlobalTheory_Ex_UnitNorm_valF_res__f131a48669c8
