-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorusCoord.map_mt_eq_archMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:50:46.383426+00:00
-- url     : https://prove2.me/submissions/34575abd-f773-4829-8d1e-cbe688b778c9

import Mathlib
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_71.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralSiegelConeInvModulusLtTopWeilStatement
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_2f.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelDomainReduction
import Definitions.hex_98.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutPMulCutP
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_51.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjArchOfInfEmbArchPi
import Definitions.hex_d4.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InversePointTorusScaling
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_33.hex_3f.Thm_GlobalTheory_AdelicU_eq_infProj
import Theorems.hex_79.hex_49.Thm_GlobalTheory_AdelicU_infMat_infProj
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_43.hex_4e.Thm_GlobalTheory_Orb_archMat_eq_archEquiv
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.SiegelFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open NumberField IsDedekindDomain Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCoord
variable {K : Type} [CommRing K] {n r : ℕ} {X Y : Matrix (Fin n) (Fin r) K} {Rx Ry : Matrix (Fin r) (Fin n) K}
namespace GlobalTheory.CompanionTheory.TorusCoord
theorem _root_.solution {D : D7} {θ : InfFam D} (hθ : IsInfFam θ) (V : HSp D) (ρ : D.what₂.Tau) (a : GA D V) :
    (Formalism.L2.Theta.mt V a).map (fun x => θ ρ (infPart D x)) =
      GlobalTheory.Orb.archMat D.sp.cm.sig V.gram (embOverOf D ρ) (projArch D.sp.cm.sig V.gram (placeOf D ρ) a) := by
  have e := eq_infProj hθ (embOverOf D ρ) rfl
  have h := infMat_infProj (J := V.gram) (isCMExt_host D) (embOverOf D ρ) a
  rw [← e] at h
  refine Eq.trans ?_ (h.trans (GlobalTheory.Orb.archMat_eq_archEquiv V.gram (isCMExt_host D) _ _).symm)
  ext i j
  rfl
end GlobalTheory.CompanionTheory.TorusCoord
