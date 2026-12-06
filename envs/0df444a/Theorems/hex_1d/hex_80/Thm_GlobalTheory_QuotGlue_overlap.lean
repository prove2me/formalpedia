-- Prove2me | Theorems.hex_1d.hex_80.Thm_GlobalTheory_QuotGlue_overlap
-- name    : GlobalTheory.QuotGlue.overlap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:44:33.403518+00:00
-- url     : https://prove2.me/theorems/1d80979f-a88d-592a-98c2-c8ea548a62fb
-- title:
--   Quot Glue: overlap
-- statement:
--   The Quot Glue construction uses the overlap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/HeckeQuotientOfOpenCoverReducedBase.lean#L260-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/HeckeQuotientOfOpenCoverReducedBase.lean#L260-L298

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_26.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsogOfSurjectiveBaseChange
import Definitions.hex_50.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsogenyPullbackHeckeModuliObject
import Definitions.hex_47.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeOfIsPullback
import Definitions.hex_97.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeQuotientClassifyingMapIsogenyUniqueStatement
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_a3.hex_64.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeQuotientOfOpenCoverReducedBase
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.HkFam
noncomputable section
open GlobalTheory GlobalTheory.QuotGlue
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}

theorem GlobalTheory.QuotGlue.overlap (Xo : Moduli D l) {𝔓 : Ideal (𝓞 E)} {p i : ℕ} {S V₁ V₂ : Scheme.{0}} [IsReduced S]
    {s : S ⟶ Sp (KA l)} {o : Ob D l s} {K : Set o.t.G.left} (hA : admitted l 𝔓 p) (hH : HeckeSet D o.t 𝔓 p i K)
    {f₁ : V₁ ⟶ S} {f₂ : V₂ ⟶ S} [IsOpenImmersion f₁] [IsOpenImmersion f₂]
    {o₁ a₁ : Ob D l (f₁ ≫ s)} {o₂ a₂ : Ob D l (f₂ ≫ s)} (m₁ : ObjMap o₁ o f₁) (m₂ : ObjMap o₂ o f₂)
    {ψ₁ : o₁.t.G ⟶ a₁.t.G} {ψ₂ : o₂.t.G ⟶ a₂.t.G} (hI₁ : IsIsog o₁ a₁ p ψ₁) (hI₂ : IsIsog o₂ a₂ p ψ₂)
    (hK₁ : KerSet ψ₁ (m₁.cm.F ⁻¹' K)) (hK₂ : KerSet ψ₂ (m₂.cm.F ⁻¹' K)) {c₁ : V₁ ⟶ Xo.X} {c₂ : V₂ ⟶ Xo.X}
    (hc₁ : c₁ ≫ Xo.s = f₁ ≫ s) (hc₂ : c₂ ≫ Xo.s = f₂ ≫ s) (n₁ : ObjMap a₁ Xo.univ c₁) (n₂ : ObjMap a₂ Xo.univ c₂) :
    pullback.fst f₁ f₂ ≫ c₁ = pullback.snd f₁ f₂ ≫ c₂ ∧
      pullback.fst m₁.cm.F m₂.cm.F ≫ ψ₁.left ≫ n₁.cm.F = pullback.snd m₁.cm.F m₂.cm.F ≫ ψ₂.left ≫ n₂.cm.F := by sorry
