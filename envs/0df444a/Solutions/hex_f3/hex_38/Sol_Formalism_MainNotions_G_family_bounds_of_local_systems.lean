-- Prove2me | solution 1 for Formalism.MainNotions.G.family_bounds_of_local_systems
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:54:25.294159+00:00
-- url     : https://prove2.me/submissions/63d4276c-b60e-4b22-8c1a-8afadb3f1859

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4a.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities
import Definitions.hex_8a.hex_4f.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths
import Definitions.hex_b6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_18.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_93.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ProofLW
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_ab.hex_63.Def_Development_AutomorphicArithmetic_OrbitLabellings_GalEArithFrobEqIotaHP
import Definitions.hex_49.hex_5e.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_SplitLow
import Definitions.hex_a4.hex_eb.Def_Lemmata_GeneralBFactUpperBis_Imports
import Definitions.hex_47.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCountTheoremWithConstants
import Theorems.hex_84.hex_c6.Thm_Formalism_MainNotions_G_Ev_and
import Theorems.hex_51.hex_19.Thm_Formalism_MainNotions_G_La_nonneg
import Theorems.hex_ad.hex_e5.Thm_Formalism_MainNotions_G_family_unit_bound_of_comparison
import Theorems.hex_3b.hex_1a.Thm_Formalism_MainNotions_G_family_lattice_bound_low_term
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_78.hex_9f.Thm_Formalism_MainNotions_G_Joints_expBound_of
import Theorems.hex_c9.hex_76.Thm_Formalism_MainNotions_G_Joints_linear_programming_input_of_hypotheses
import Theorems.hex_37.hex_c4.Thm_Formalism_MainNotions_G_Joints_weylSandwich_of_model
import Theorems.hex_b7.hex_12.Thm_Formalism_MainNotions_G_TopChoiceBounds_family_band_ratio_holds
import Theorems.hex_91.hex_7e.Thm_Formalism_MainNotions_G_TopChoiceBounds_family_order_bound_holds
import Theorems.hex_0f.hex_57.Thm_Formalism_MainNotions_G_rho_le_rhoB
import Theorems.hex_8c.hex_35.Thm_Formalism_MainNotions_UnusedSlot33_field_lemmas_except_seven


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.G
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.G
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (hf : Fam1 Fm) (hNum : NumCmpF Fm) (h1 : 1 ≤ Fm.GK.Pr1)
    (h2 : 1 ≤ Fm.GK.CN) (hCe : 1 ≤ Fm.cX.Ce) (hLa : 0 < Fm.GK.La) (hCb : Ev Fm fun x i => CbLarge Fm.GK (Fm.L x i).sc) :
    Fam0 Fm := by
  obtain ⟨C₅, h59⟩ := UnusedSlot33.field_lemmas_except_seven
  obtain ⟨xm, hm⟩ := hf.model
  obtain ⟨x1, hx1⟩ := Ev.x1 Fm
  exact ⟨TopChoiceBounds.family_order_bound_holds Fm, TopChoiceBounds.family_band_ratio_holds Fm, hf.p6G,
    ⟨100, fun x i => (h59 (Fm.D x i) (Fm.L x i).sc).2.2.2.1⟩, hf.gatE, hf.gatY,
    fun h6 h7 => by
      obtain ⟨x0, h⟩ := ((((h6.and h7).and hf.stdSub).and hf.hypI).and hf.hypII).and hCb
      exact ⟨x0, fun x hx i => Joints.linear_programming_input_of_hypotheses _ _ _ _ _ (h x hx i).1.1.1.1.1 (h x hx i).1.1.1.1.2
        (h x hx i).1.1.1.2 hf.lpBC (h x hx i).1.1.2 (h x hx i).1.2
        (rho_le_rhoB _ _ _ Fm.GK_nonneg.2.1 (La_nonneg Fm.GK_nonneg.1 _) (h x hx i).2)⟩,
    ⟨xm, fun x hx i => Joints.weylSandwich_of_model _ (hm x hx i)⟩,
    ⟨x1, fun x hx i => Joints.expBound_of _ _ _ Fm.cX.Ce hCe (Fm.ex x (hx1 x hx i) i).ep_def (Fm.params x (hx1 x hx i) i)
      (Fm.gatT x i)⟩,
    family_unit_bound_of_comparison Fm hf hNum h1 h2, family_lattice_bound_low_term Fm hf hNum h1⟩
end Formalism.MainNotions.G
