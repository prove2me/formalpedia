-- Prove2me | solution 1 for ModelDimension.Spread.spec_bor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:07:18.243781+00:00
-- url     : https://prove2.me/submissions/897f94f0-4508-4b9e-a46c-e48fe0de3e5c

import Mathlib
import Definitions.hex_62.hex_e8.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenSpecDesc
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_22.hex_c3.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_TestMem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_0a.hex_9b.Thm_Formalism_L2_Pj_frBorBC
import Theorems.hex_f8.hex_ef.Thm_Formalism_L2_Pj_frBor_descend
import Theorems.hex_df.hex_ff.Thm_Formalism_L2_Pj_frMap_cancel
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_37.hex_7a.Thm_GlobalTheory_Reg_evLaws_genFr_atlas
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open ModelDimension ModelDimension.Spread
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
namespace ModelDimension.Spread
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra c.F Ω] {S₁ S₂ : Type} [CommRing S₁] [Algebra c.F S₁] [CommRing S₂]
    [Algebra c.F S₂] (φ₁ : S₁ →ₐ[c.F] Ω) (φ₂ : S₂ →ₐ[c.F] Ω) {y₁ : FrPt Xo c S₁} {y₂ : FrPt Xo c S₂}
    {z₁ z₂ : FrPt Xo c Ω} {t : Ix Dw → Ωˣ} (h₁ : FrMap φ₁ y₁ z₁) (h₂ : FrMap φ₂ y₂ z₂) (hb : FrBor t z₁ z₂)
    (A : Subring Ω) (hA₁ : ∀ r, φ₁ r ∈ A) (hA₂ : ∀ r, φ₂ r ∈ A) (hAt : ∀ k, (((t k)⁻¹ : Ωˣ) : Ω) ∈ A)
    {L : Type} [CommRing L] [Algebra c.F L] (ev : A →+* L) (ψ₁ : S₁ →ₐ[c.F] L) (ψ₂ : S₂ →ₐ[c.F] L)
    (e₁ : ∀ r, ψ₁ r = ev ⟨_, hA₁ r⟩) (e₂ : ∀ r, ψ₂ r = ev ⟨_, hA₂ r⟩) {w₁ w₂ : FrPt Xo c L}
    (k₁ : FrMap ψ₁ y₁ w₁) (k₂ : FrMap ψ₂ y₂ w₂) : ∃ t' : Ix Dw → Lˣ, FrBor t' w₁ w₂ := by
  have hL := (GlobalTheory.Reg.evLaws_genFr_atlas E H Dw l Xo c).1
  have hc : ∀ a : c.F, algebraMap c.F Ω a ∈ A := fun a => by
    rw [← φ₁.commutes]; exact hA₁ _
  let D : Subalgebra c.F Ω := { A with algebraMap_mem' := hc }
  let evD : D →ₐ[c.F] L :=
    { toFun := fun x => ev ⟨x.1, x.2⟩
      map_one' := map_one ev
      map_mul' := fun x y => map_mul ev ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
      map_zero' := map_zero ev
      map_add' := fun x y => map_add ev ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
      commutes' := fun a => by
        rw [← ψ₁.commutes a, e₁]
        exact congrArg ev (Subtype.ext (φ₁.commutes a).symm) }
  let χ₁ : S₁ →ₐ[c.F] D := φ₁.codRestrict D hA₁
  let χ₂ : S₂ →ₐ[c.F] D := φ₂.codRestrict D hA₂
  obtain ⟨u₁, hu₁⟩ := hL.bc _ _ χ₁ y₁
  obtain ⟨u₂, hu₂⟩ := hL.bc _ _ χ₂ y₂
  have g₁ : FrMap D.val u₁ z₁ := frMap_cancel _ _ _ χ₁ D.val y₁ u₁ z₁ hu₁ h₁
  have g₂ : FrMap D.val u₂ z₂ := frMap_cancel _ _ _ χ₂ D.val y₂ u₂ z₂ hu₂ h₂
  obtain ⟨tD, hD, -⟩ := frBor_descend D.val Subtype.val_injective g₁ g₂ hb (fun k => ⟨⟨_, hAt k⟩, rfl⟩)
  have m₁ : FrMap evD u₁ w₁ := frMap_cancel _ _ _ χ₁ evD y₁ u₁ w₁ hu₁
    (by rw [show evD.comp χ₁ = ψ₁ from AlgHom.ext fun r => (e₁ r).symm]; exact k₁)
  have m₂ : FrMap evD u₂ w₂ := frMap_cancel _ _ _ χ₂ evD y₂ u₂ w₂ hu₂
    (by rw [show evD.comp χ₂ = ψ₂ from AlgHom.ext fun r => (e₂ r).symm]; exact k₂)
  exact ⟨_, frBorBC _ _ evD _ _ _ _ _ hD m₁ m₂⟩
end ModelDimension.Spread
