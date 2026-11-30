-- Prove2me | solution 1 for GlobalTheory.ArcPull.psiUnitOn_univ_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:06:50.155023+00:00
-- url     : https://prove2.me/submissions/2ca6e120-c220-4db3-b560-6d1fc00f2313

import Mathlib
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_65.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValEqOfAppInjective
import Definitions.hex_06.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBimultOfIsPullDeg
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Theorems.hex_96.hex_b0.Thm_GlobalTheory_TauPull_gm_injective_of_dense
import Theorems.hex_19.hex_73.Thm_GlobalTheory_TauPull_jK_mem
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_29.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_corr
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_27.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pullGen
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'}
variable {D : DegPre R} {D' : DegPre R'} (hD : IsPullDeg φ D D')
variable {O : Type} [CommRing O] [StarRing O] [Module O D.X] [Module O D'.X]
namespace GlobalTheory.ArcPull
theorem _root_.solution (D : DegPre R) (χ : D.X) : PsiUnitOn D χ Set.univ ↔
    ∃ t : LB.Gen (LB.LinComb D.P.L (K := PUnit) (Y := Sp R) (fun _ => (D.c χ).left) (fun _ => -1)), t.IsGen ∧
      LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ t (jK R)) (D.psi χ) := by
  have hss : Subsingleton (TK R).left := inferInstanceAs (Subsingleton (PrimeSpectrum (FractionRing R)))
  obtain ⟨z⟩ : Nonempty (TK R).left := inferInstanceAs (Nonempty (PrimeSpectrum (FractionRing R)))
  have dn := TauPull.jK_mem (R := R) z
  have inj := TauPull.gm_injective_of_dense (jK R) z dn
  constructor
  · intro H
    have glue : ∀ j : PUnit → D.P.L.ι, ∃ s : Γ(Sp R, LB.wchart D.P.L (Y := Sp R) (fun _ : PUnit => (D.c χ).left) j)ˣ,
        jK R z ∈ LB.wchart D.P.L (Y := Sp R) (fun _ : PUnit => (D.c χ).left) j →
        gm (jK R) z _ s = gm (𝟙 _) z (LB.wchart D.P.L (fun _ : PUnit => D.xK χ) j) ((D.psi χ).s j) := by
      intro j
      let U := LB.wchart D.P.L (Y := Sp R) (fun _ : PUnit => (D.c χ).left) j
      have loc : ∀ V : {V : (Sp R).Opens // IsAffineOpen V ∧ V ≤ U}, ∃ s : Γ(Sp R, V.1)ˣ, jK R z ∈ V.1 →
          gm (jK R) z _ s = gm (𝟙 _) z (LB.wchart D.P.L (fun _ : PUnit => D.xK χ) j) ((D.psi χ).s j) := by
        rintro ⟨V, hV, hU⟩
        have h : jK R ⁻¹ᵁ V ≤ (LB.LinComb D.P.L (K := PUnit) (fun _ => D.xK χ) (fun _ => -1)).U j :=
          fun y hy => Set.mem_iInter.2 fun k => Set.mem_iInter.1 (hU hy) k
        obtain ⟨r, hr, e⟩ := H j V hV (Set.subset_univ _) (fun y hy => Set.mem_iInter.1 (hU hy) PUnit.unit) h
        refine ⟨hr.unit, fun hz => ?_⟩
        have e' : pullU (jK R) V hr.unit = res h ((D.psi χ).s j) := Units.ext e
        have p := gm_pull (𝟙 _) (jK R) z V hz hr.unit
        rw [Category.id_comp, e'] at p
        exact p.symm.trans (gm_res (𝟙 _) z h hz _)
      choose s hs using loc
      obtain ⟨a, ha⟩ := glue_unit U (fun V : {V : (Sp R).Opens // IsAffineOpen V ∧ V ≤ U} => V.1) (fun V => V.2.2)
        (fun y hy => by
          obtain ⟨_, ⟨V, hV, rfl⟩, hy', hle⟩ := (Sp R).isBasis_affineOpens.exists_subset_of_mem_open hy U.isOpen
          exact Opens.mem_iSup.2 ⟨⟨V, hV, hle⟩, hy'⟩) s (fun V V' y hy => by
          have hz : jK R z ∈ V.1 ⊓ V'.1 := dn _ ⟨y, hy⟩
          have : res (inf_le_left : V.1 ⊓ V'.1 ≤ _) (s V) = res inf_le_right (s V') := inj _ hz
            ((gm_res _ z _ hz _).trans ((hs V hz.1).trans ((gm_res _ z _ hz _).trans (hs V' hz.2)).symm))
          exact (gm_res _ y inf_le_left hy _).symm.trans ((congrArg (gm _ y _) this).trans (gm_res _ y _ hy _)))
      refine ⟨a, fun hz => ?_⟩
      obtain ⟨_, ⟨V, hV, rfl⟩, hy', hle⟩ := (Sp R).isBasis_affineOpens.exists_subset_of_mem_open hz U.isOpen
      exact (gm_res _ z hle hy' a).symm.trans ((congrArg (gm _ z _) (ha ⟨V, hV, hle⟩)).trans (hs ⟨V, hV, hle⟩ hy'))
    choose s hs using glue
    refine ⟨⟨s⟩, fun j j' => unit_ext fun y hy => congrArg (gm _ y _) ?_, corr_of_val D.P.isLB fun y J hJ => ?_⟩
    · have hz : jK R z ∈ LB.wchart D.P.L (Y := Sp R) (fun _ : PUnit => (D.c χ).left) j ⊓
          LB.wchart D.P.L (Y := Sp R) (fun _ : PUnit => (D.c χ).left) j' := dn _ ⟨y, hy⟩
      refine inj _ hz (((gm_res _ z _ hz _).trans (hs j hz.1)).trans (Eq.symm ?_))
      refine ((map_mul _ _ _).trans (congrArg₂ (· * ·) (gm_linComb D.P.L _ _ (jK R) z j j' hz.1 hz.2)
        ((gm_res _ z _ hz _).trans (hs j' hz.2)))).trans (Eq.symm ?_)
      refine (gen_trans (D.psi_gen χ) (𝟙 _) z (j' := j') (Set.mem_iInter.2 fun k => Set.mem_iInter.1 hz.1 k)
        (Set.mem_iInter.2 fun k => Set.mem_iInter.1 hz.2 k)).trans (congrArg₂ (· * ·) ?_ rfl)
      simp only [trF, Category.id_comp]
      rfl
    · obtain rfl : y = z := Subsingleton.elim _ _
      rw [val_pull hJ, Category.id_comp, val_of (D.psi χ) _ y J (fun _ => J (D.xK χ)) (fun _ => by rw [Category.id_comp])]
      exact hs _ (hJ.mem _ _)
  · rintro ⟨t, -, H⟩ j V _ _ hle h
    have le : V ≤ LB.wchart D.P.L (Y := Sp R) (fun _ : PUnit => (D.c χ).left) j :=
      fun y hy => Set.mem_iInter.2 fun k => hle hy
    refine ⟨(res le (t.s j)).val, Units.isUnit _, ?_⟩
    have : pullU (jK R) V (res le (t.s j)) = res h ((D.psi χ).s j) := unit_ext fun y hy => by
      refine (gm_pull (𝟙 _) (jK R) y V hy _).trans ((gm_res _ y le hy _).trans (Eq.trans ?_ (gm_res _ y h hy _).symm))
      exact (gm_pullGen D.P.L _ _ t (jK R) (𝟙 _) y j (h hy)).symm.trans
        (gm_corr D.P.L H (𝟙 _) y (j PUnit.unit) (h hy) (h hy))
    exact congrArg Units.val this
end GlobalTheory.ArcPull
