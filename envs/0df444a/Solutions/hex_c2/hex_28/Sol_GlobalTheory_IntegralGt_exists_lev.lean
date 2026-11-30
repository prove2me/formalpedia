-- Prove2me | solution 1 for GlobalTheory.IntegralGt.exists_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:15:32.72944+00:00
-- url     : https://prove2.me/submissions/9ce0397c-5a5b-425d-baa8-2dfcabe45410

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitLevels
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_9e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMaximalComapMaximalIdealOO
import Definitions.hex_cb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestFieldFiniteOverPadicStatement
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_cc.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusExtensionPointOfIntegralModelPoint
import Theorems.hex_e3.hex_66.Thm_GlobalTheory_IntegralGt_exists_gtPt
import Theorems.hex_5b.hex_af.Thm_GlobalTheory_IntegralGt_valR_eq_of_val
import Theorems.hex_8e.hex_d5.Thm_GlobalTheory_IntegralGt_exists_gtPtF
import Theorems.hex_64.hex_99.Thm_GlobalTheory_IntegralGt_exists_finset_factor
import Theorems.hex_f9.hex_15.Thm_GlobalTheory_IntegralGt_exists_complete_subring
import Theorems.hex_4e.hex_d9.Thm_GlobalTheory_T_testField_finite_over_padic
import Theorems.hex_06.hex_f8.Thm_GlobalTheory_ZH_mem_OO_iff
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f9.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_cpt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.IntegralGt
namespace GlobalTheory.IntegralGt
theorem _root_.solution : GlobalTheory.UT.LL → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (p : ℕ) [Fact p.Prime] (y₀ : S.R →+* PadicAlgCl p) (u : ρ.UTest p y₀) (c : Sp (OO p) ⟶ u.G.left), c ≫ u.G.hom = spMap u.j → ∃ g, u.Lev c g := by
  intro _ o Ω _ _ _ _ S ρ p _ y₀ u c hc
  obtain ⟨h0, hloc, hinj, K, -, hK⟩ := GlobalTheory.T.testField_finite_over_padic o Ω S ρ p y₀ u
  have := u.complete
  have := u.U.smooth
  have hL := u.D.toPre.P.isLB
  have hZ : ∀ a : ℤ_[p], padicIntToOO p a ∈ u.j.range := fun a => by
    have h1 : (padicIntToOO p a : PadicAlgCl p) ∈ (K : Set (PadicAlgCl p)) := K.algebraMap_mem (a : ℚ_[p])
    rw [hK] at h1
    obtain ⟨x, hx⟩ := h1
    obtain ⟨v, rfl⟩ := (u.norm_le x).1 (hx ▸ (mem_OO_iff _).1 (padicIntToOO p a).2)
    exact ⟨v, Subtype.ext hx⟩
  obtain ⟨s, hs⟩ := exists_finset_factor u.j u.G.hom c hc
  obtain ⟨W, _, _, φ, io, hio, hφ, hsW, hW⟩ := exists_complete_subring u.j hinj hZ s
  obtain ⟨c', hc₁, hc₂⟩ := hs W φ io hio hφ hsW
  obtain ⟨ξ, hξ⟩ := exists_gtPt u.U.toUnifPre (φ := φ) (Over.homMk c' hc₂)
  let σ : TF (R := u.V) (PadicAlgCl p) ⟶ Over.mk (spMap φ) := Over.homMk (gPt p ≫ spMap io) (by
    show (gPt p ≫ spMap io) ≫ spMap φ = jFK (R := u.V) (PadicAlgCl p) ≫ jK u.V
    simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [RingHom.comp_assoc, hφ]
    rfl)
  obtain ⟨g, hb, hv⟩ := exists_gtPtF ξ σ
  refine ⟨g, spMap io ≫ ξ.b.left, ?_, fun e ce hce => ?_⟩
  · rw [hb, ← Category.assoc]; rfl
  have hne : u.lev e ≠ ⊤ := by
    refine ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal (OO p)).ne_top (Ideal.map_le_iff_le_comap.2 ?_)
    exact (Ideal.pow_le_self e.succ_ne_zero).trans (IsLocalRing.map_maximalIdeal_le u.j |> Ideal.map_le_iff_le_comap.1)
  have : Nontrivial (OO p ⧸ u.lev e) := Ideal.Quotient.nontrivial_iff.2 hne
  have : IsLocalRing (OO p ⧸ u.lev e) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk (u.lev e)) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨h₁, h₂⟩ := hξ e _ (spMap (Ideal.Quotient.mk (u.lev e)) ≫ spMap io) ce (by
    rw [hce, ← hc₁, Category.assoc]; rfl)
  refine ⟨h₁.trans (Category.assoc _ _ _), fun χ jj hjj => ?_⟩
  obtain ⟨m₁, v₁⟩ := valR_eq_of_val hL ((u.U.gt e).t_gen χ) (ξ.isGen χ) ce
    (spMap (Ideal.Quotient.mk (u.lev e)) ≫ spMap io)
    (fun k => ((TorusCoord.comp_eq_of_left ξ.b (u.U.gt e).pG _ ce h₁.symm).1 χ k).symm) (h₂ χ) jj hjj
  have m₂ : ⊤ ≤ spMap io ⁻¹ᵁ LB.wchart u.D.toPre.P.L (DegPre.gtφT u.D.toPre _ ξ.b χ) jj := by
    refine (top_le_iff_cpt _ _).2 ?_
    have := (top_le_iff_cpt _ _).1 m₁
    have e1 : spMap (Ideal.Quotient.mk (u.lev e)) (cpt _) = cpt (OO p) :=
      IsLocalRing.comap_closedPoint (Ideal.Quotient.mk (u.lev e))
    rw [← e1]
    exact this
  obtain ⟨-, v₂⟩ := valR_eq_of_val hL (ξ.isGen χ) (g.isGen χ) (gPt p ≫ spMap io) (𝟙 _)
    (fun k => ((TorusCoord.comp_eq_of_left ξ.b g.b σ.left (𝟙 _)
      ((congrArg (·.left) hb).symm.trans (Category.id_comp _).symm)).1 χ k).trans
        (congrArg (𝟙 _ ≫ ·) (congrFun (TorusCoord.gtφT_eq g.b χ) k).symm))
    (fun z J hJ => (hv χ z J hJ).symm) jj (fun _ _ => m₂ trivial)
  exact ⟨valR (spMap io) _ ((ξ.s χ).s jj).val,
    (GlobalTheory.Points.valR_spMap_comp (OO p).subtype _ _ m₂ _).symm.trans v₂,
    (GlobalTheory.Points.valR_spMap_comp _ _ _ m₂ _).symm.trans v₁.symm⟩
end GlobalTheory.IntegralGt
