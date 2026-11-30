-- Prove2me | solution 1 for GlobalTheory.FrameCmp.GeoCmp.exists_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:05:26.438885+00:00
-- url     : https://prove2.me/submissions/c49bed18-4078-44e8-83a3-a723c802d646

import Mathlib
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_4d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoOfAmpleDeterminantFrames
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_0d.hex_0e.Thm_GlobalTheory_FrameCmp_Ind_unique
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_05.hex_95.Thm_GlobalTheory_FrameCmp_TraitCmp_field
import Theorems.hex_e9.hex_07.Thm_GlobalTheory_FrameCmp_TraitCmp_exists_unit
import Theorems.hex_a2.hex_c7.Thm_GlobalTheory_FrameCmp_genPt_iff
import Theorems.hex_52.hex_04.Thm_GlobalTheory_FrameCmp_gs_fromSpec
import Theorems.hex_59.hex_34.Thm_GlobalTheory_FrameCmp_exists_spMap
import Theorems.hex_75.hex_97.Thm_GlobalTheory_FrameCmp_ev_spMap
import Theorems.hex_06.hex_dd.Thm_GlobalTheory_FrameCmp_exists_domain_chart
import Theorems.hex_e9.hex_bf.Thm_GlobalTheory_FrameCmp_unit_ext_genPt
import Theorems.hex_29.hex_6b.Thm_GlobalTheory_FrameCmp_charZero_chart
import Theorems.hex_b6.hex_78.Thm_GlobalTheory_FrameCmp_GeoCmp_traitCmp
import Theorems.hex_97.hex_ac.Thm_GlobalTheory_FrameCmp_GeoCmp_field
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_a9.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_H1_gs_fromSpec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.FrameCmp
variable {Z : Scheme.{0}} (P : Probes Z)
variable {P} {R R' : Type} [CommRing R] [CommRing R'] {l m n : ℕ}
variable {x : Sp R ⟶ Z} {b : Fin n → P.F} {b' : Fin m → P.F} {b'' : Fin l → P.F}
variable {Z : Scheme.{0}} {P : Probes Z} {n m : ℕ}
variable [IsLocallyNoetherian Z] (hZ : Geo.Tor.IsNormalScheme Z) (z : Z ⟶ Sp ℤ) [Flat z]
include hZ
include z
namespace GlobalTheory.FrameCmp
namespace GeoCmp
theorem _root_.solution {V : Z.Opens} {b b' : Fin n → P.F} (h : GeoCmp V b b') : ∃ u : Γ(Z, V)ˣ,
    ∀ (K : Type) [Field K] (x : Sp K ⟶ Z) (pt : Sp K), x pt ∈ V → GenPt (x pt) →
      ∃ M, Rel x b' M b ∧ ev (𝟙 _) pt M.det = (gm x pt V u).val := by
  have loc : ∀ p : V, ∃ (W : Z.Opens) (u : Γ(Z, W)ˣ), p.1 ∈ W ∧ W ≤ V ∧
      ∀ (K : Type) [Field K] (x : Sp K ⟶ Z) (pt : Sp K), x pt ∈ W → GenPt (x pt) →
        ∃ M, Rel x b' M b ∧ ev (𝟙 _) pt M.det = (gm x pt W u).val := by
    intro p
    obtain ⟨W, hW, hpW, hle, _, _⟩ := exists_domain_chart hZ p.2
    have := charZero_chart z hW
    have : IsNoetherianRing Γ(Z, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
    obtain ⟨u, hu⟩ := (h.traitCmp hW hle).exists_unit
    refine ⟨W, u, hpW, hle, fun K _ x pt hx hg => ?_⟩
    obtain ⟨ψ, rfl⟩ := exists_spMap hW x pt hx
    obtain ⟨M, hM, hd⟩ := hu K ψ ((genPt_iff (R := Γ(Z, W)) hW.fromSpec ψ pt).1 hg)
    refine ⟨M, hM, ?_⟩
    rw [hd, ← gs_unit _ _ _ hx, gs_fromSpec, ev_spMap]
  choose W u hp hle hu using loc
  obtain ⟨s, hs⟩ := glue_unit V W hle (fun p hp' => TopologicalSpace.Opens.mem_iSup.2 ⟨⟨p, hp'⟩, hp _⟩) u
    (fun i j y hy => by
      have e : res (inf_le_left : W i ⊓ W j ≤ W i) (u i) = res inf_le_right (u j) :=
        unit_ext_genPt hZ fun K _ x pt hx hg => by
          obtain ⟨M, hM, hd⟩ := hu i K x pt hx.1 hg
          obtain ⟨M', hM', hd'⟩ := hu j K x pt hx.2 hg
          rw [gm_res _ _ _ hx, gm_res _ _ _ hx]
          refine Units.ext ?_
          rw [← hd, ← hd', (h.field hZ z x pt (hle i hx.1) hg).1.unique hM hM']
      exact (gm_res _ y inf_le_left hy _).symm.trans ((congrArg (gm _ y _) e).trans (gm_res _ y inf_le_right hy _)))
  refine ⟨s, fun K _ x pt hx hg => ?_⟩
  obtain ⟨M, hM, hd⟩ := hu ⟨_, hx⟩ K x pt (hp _) hg
  exact ⟨M, hM, by rw [hd, ← hs, gm_res _ _ _ (hp ⟨_, hx⟩)]⟩
end GeoCmp
end GlobalTheory.FrameCmp
