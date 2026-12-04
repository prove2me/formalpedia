-- Prove2me | solution 1 for GlobalTheory.SpecTangent.spec_tangent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:39:49.949173+00:00
-- url     : https://prove2.me/submissions/c728d878-6bc7-4d8e-ba8e-73ab92e0a10e

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_7a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFormalConvergence
import Definitions.hex_70.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SvalEqSumOfHasVal
import Definitions.hex_3b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CoordsDetermineFamily
import Definitions.hex_2a.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsEvLePreimage
import Definitions.hex_eb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecScalOfIsPullSec
import Definitions.hex_e6.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermMemConvLaurent
import Definitions.hex_a6.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyProjCoordsConvergentCoefficientsStatement
import Definitions.hex_a3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueLiftCoordsLocalSubringStatement
import Definitions.hex_e8.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentConstantDirectionSpecialisesDeriv
import Theorems.hex_fe.hex_39.Thm_GlobalTheory_SpecTangent_eq_dualMapR
import Theorems.hex_c1.hex_30.Thm_GlobalTheory_SpecTangent_dualMapR_add
import Theorems.hex_96.hex_5b.Thm_GlobalTheory_SpecTangent_base_dualMapR
import Theorems.hex_99.hex_da.Thm_GlobalTheory_SpecTangent_dualMapR_injective
import Theorems.hex_72.hex_9f.Thm_GlobalTheory_SpecTangent_isLocalRing_dual
import Theorems.hex_7d.hex_d3.Thm_GlobalTheory_SpecTangent_isLocalHom_dualMapR
import Theorems.hex_a9.hex_d2.Thm_GlobalTheory_SpecTangent_le_of_isLocalHom
import Theorems.hex_5b.hex_3d.Thm_GlobalTheory_SpecTangent_exists_lift_open
import Theorems.hex_f5.hex_c8.Thm_GlobalTheory_SpecTangent_exists_coords_tan
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_1f.hex_64.Thm_GlobalTheory_ArcSectionValue_exists_chart_local
import Theorems.hex_b0.hex_5a.Thm_GlobalTheory_ArcSectionValue_isLocalRing_germ
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_0b.hex_eb.Thm_GlobalTheory_FormalValue_valR_spMap
import Theorems.hex_40.hex_39.Thm_GlobalTheory_HolHom_valR_spMap
import Theorems.hex_26.hex_de.Thm_GlobalTheory_SpecCoord_comp_le_preimage
import Theorems.hex_05.hex_c6.Thm_GlobalTheory_SpecCoord_germ_le_preimage
import Theorems.hex_56.hex_99.Thm_GlobalTheory_SpecCoord_spec_coords
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_e7.hex_00.Thm_GlobalTheory_T_existsUnique_lift_coords_localSubring
import Theorems.hex_0d.hex_09.Thm_GlobalTheory_T_nonempty_projCoords_convergent_coefficients
import Theorems.hex_b2.hex_20.Thm_GlobalTheory_coords_determine_family
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.SpecTangent
open TrivSqZeroExt
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {S : Scheme.{0}}
  {A : AnArc (𝓞 E)} {t : SAB H S} {y : Sp ℂ⸨X⸩ ⟶ S} {Φ : GenPts A t y}
namespace GlobalTheory.SpecTangent
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)] (D : Datum H) (l : Level H) (B : Type) [CommRing B] (bb : Base l B) (S : Scheme.{0}) [IsLocallyNoetherian S] (s : S ⟶ Sp B) (o : Obj D l bb s) (A : AnArc (𝓞 E)) (y : Sp ℂ⸨X⸩ ⟶ S) (Φ : GenPts A o.t y) (Γ : Germs) (Ψ : SpecPts Φ Γ), AnFin A → Φ.Rational → ∀ (z₀ : A.V) (ν : Sp (DualNumber ℂ⸨X⸩) ⟶ pullback o.t.G.hom y), Φ.IsTan z₀ ν → ∃ T' ≥ Ψ.T, ∀ (w : ℂ) (hw : Ψ.T < w.im), T' < w.im → ∃ νt : Sp (DualNumber (Γ.R w)) ⟶ o.t.G.left, νt ≫ o.t.G.hom = spMap (algebraMap (Γ.R w) (DualNumber (Γ.R w))) ≫ spMap (Subalgebra.inclusion (Γ.le Ψ.T w hw)).toRingHom ≫ Ψ.yT ∧ (∀ ρ : DualNumber (Γ.R w) →+* DualNumber ℂ⸨X⸩, (∀ r, ρ (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (r : ℂ⸨X⸩)) → ρ DualNumber.eps = DualNumber.eps → spMap ρ ≫ νt = ν ≫ pullback.fst _ _) ∧ ∀ ρ : DualNumber (Γ.R w) →+* DualNumber ℂ, (∀ r, ρ (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (Γ.ev w r)) → ρ DualNumber.eps = DualNumber.eps → spMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ≫ spMap ρ ≫ νt = (Ψ.pi w 0).left ∧ ∀ (W : o.t.G.left.Opens) (f : Γ(o.t.G.left, W)), ⊤ ≤ (Ψ.pi w 0).left ⁻¹ᵁ W → TrivSqZeroExt.snd (valR (spMap ρ ≫ νt) W f) = fderiv ℂ (fun v => valAt' (Ψ.pi w v).left W f) 0 z₀ := by
  intro hL hL₂ E _ _ _ H _ D l B _ bb S _ s o A y Φ Γ Ψ hA hΦ z₀ ν hν
  obtain ⟨C⟩ := T.nonempty_projCoords_convergent_coefficients hL hL₂ E H D l B bb S s o A y Φ hA hΦ 4 le_rfl
  obtain ⟨T₁, hT₁, d, ν', eν, hc, hd⟩ := exists_coords_tan C hν
  obtain ⟨T₂, hT₂, hT₃, hs⟩ := SpecCoord.spec_coords E H D l B bb S s o A y Φ Γ Ψ 4 C
  refine ⟨max T₁ T₂, le_max_of_le_right hT₂, fun w hw hw' => ?_⟩
  have hw₁ : T₁ < w.im := (le_max_left _ _).trans_lt hw'
  have hwC : C.T < w.im := hT₁.trans_lt hw₁
  obtain ⟨hy, hg, hv⟩ := hs w ((le_max_right _ _).trans_lt hw')
  haveI := ArcSectionValue.isLocalRing_germ Γ w
  haveI := isLocalRing_dual (R := Γ.R w)
  haveI := o.proper
  haveI : IsLocalHom (Γ.ev w).toRingHom := ⟨fun a ha => Γ.unit w a ha.ne_zero⟩
  haveI := isLocalHom_dualMapR (Γ.ev w).toRingHom
  obtain ⟨j, hj⟩ := ArcSectionValue.exists_chart_local (ν ≫ pullback.fst o.t.G.hom y) o.t.PP.isLB
  obtain ⟨u, hu⟩ := hc j hj
  obtain ⟨i₀, hi₀⟩ := C.bpf w hwC 0
  obtain ⟨x, ⟨x1, x2, x3⟩, -⟩ := T.existsUnique_lift_coords_localSubring S o.t.G o.t.PP.L C.U 4 C.n C.b (DualNumber (Γ.R w)) (DualNumber ℂ⸨X⸩)
    (dualMapR (Γ.R w).val.toRingHom)
    (spMap (algebraMap (Γ.R w) (DualNumber (Γ.R w))) ≫
      spMap (Subalgebra.inclusion (Γ.le Ψ.T w hw)).toRingHom ≫ Ψ.yT) ν'
    (fun i => inl (Subalgebra.inclusion (Γ.le C.T w hwC) (C.cf i 0)) +
      inr (Subalgebra.inclusion (Γ.le T₁ w hw₁) (d i))) j u o.t.PP.isLB C.aff C.emb
    (dualMapR_injective Subtype.val_injective) (SpecCoord.comp_le_preimage _ _ _ (hg hw))
    (by
      rw [reassoc_of% eν, pullback.condition, reassoc_of% hν.1, base_dualMapR]
      exact congrArg _ Ψ.yT_gen.symm)
    (eν ▸ hj) (fun i => by rw [hu, dualMapR_add]; rfl)
    ⟨i₀, isUnit_iff_isUnit_fst.2 (by
      rw [fst_add, fst_inl, fst_inr, add_zero]
      exact Γ.unit w _ (by rwa [Γ.ev_eq]))⟩
  refine ⟨x ≫ (o.t.G.hom ⁻¹ᵁ C.U).ι, (Category.assoc _ _ _).trans x1, fun ρ h he => ?_, fun ρ h he => ?_⟩
  · rw [eq_dualMapR (Γ.R w).val.toRingHom ρ h he, reassoc_of% x2, eν]
  obtain rfl := eq_dualMapR (Γ.ev w).toRingHom ρ h he
  choose p hp using fun v => exists_lift_open (Ψ.pi w v).left (o.t.G.hom ⁻¹ᵁ C.U) (by
    rw [← Scheme.Hom.comp_preimage, Over.w]
    exact hy)
  have key := ((coords_determine_family S o.t.G o.t.PP.L C.U 4 C.n C.b (Ψ.yw w) A.V p
    (fun i v => Conv.ev C.T w hwC (C.cf i v)) o.t.PP.isLB C.aff C.emb
    (fun v => by rw [reassoc_of% hp v]; exact Over.w _)
    (fun v k hk => by
      rw [hp] at hk
      refine ⟨Ψ.fr w k v ^ 4, pow_ne_zero _ ?_, fun i => hv i v _ k (hp v) hk⟩
      refine (((Ψ.τt_frm w hw v).1 k (SpecCoord.germ_le_preimage Γ w _ _ ?_)).map (Γ.ev w)).ne_zero
      rwa [← Ψ.pi_eq w hw v])).2 fun i => (hd i w hw₁).1).2 z₀ (spMap (dualMapR (Γ.ev w).toRingHom) ≫ x)
    (by
      rw [Category.assoc, x1, base_dualMapR, Ψ.yw_eq w hw]
      congr 3
      exact RingHom.ext fun r => Γ.ev_eq Ψ.T w hw r)
    (fun k hk => by
      rw [Category.assoc] at hk
      have hk' := le_of_isLocalHom _ _ hk
      obtain ⟨u', hu'⟩ := x3 k hk'
      refine ⟨Units.map (dualMapR (Γ.ev w).toRingHom).toMonoidHom u', fun i => ?_⟩
      have hx : ⊤ ≤ x ⁻¹ᵁ (Out.powOver o.t.G o.t.PP.L C.U 4).U (fun _ => k) :=
        fun z hz => Set.mem_iInter.2 fun _ => hk' hz
      rw [HolHom.valR_spMap _ _ _ hx, hu', map_mul, dualMapR_add,
        ← (hd i w hw₁).2, ← Γ.ev_eq, ← Γ.ev_eq]
      rfl)
  simp only [hp, Category.assoc] at key
  refine ⟨?_, fun W f hW => (key W f).2 hW⟩
  rw [← hp 0, ← (key ⊤ 0).1, Category.assoc, Category.assoc]
end GlobalTheory.SpecTangent
