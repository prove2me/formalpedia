-- Prove2me | solution 1 for GlobalTheory.SquareAgree.FinHeightBound.normFin_reindex_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:39:20.658822+00:00
-- url     : https://prove2.me/submissions/8fecb596-4951-4d36-8b78-cfaa551dc81e

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_b6.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinprodFiniteHeightTransposeGramUnitaryLe
import Theorems.hex_95.hex_bd.Thm_GlobalTheory_SquareAgree_FinHeightBound_absFin_le
import Theorems.hex_ee.hex_7a.Thm_GlobalTheory_SquareAgree_FinHeightBound_coordNorm_le_finNorm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_9a.hex_df.Thm_GlobalTheory_AdelicU_normFin_le_iff
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_29.hex_55.Thm_GlobalTheory_Orb_IsRegSS_reindex
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
noncomputable section
open GlobalTheory GlobalTheory.SquareAgree GlobalTheory.SquareAgree.FinHeightBound
open GlobalTheory.AdelicU
variable {D : D7}
namespace GlobalTheory.SquareAgree.FinHeightBound
theorem _root_.solution (X : HSp D) {d : ℕ} (e : Fin X.rank ≃ Fin d) (v : HeightOneSpectrum (𝓞 D.host.F))
    (h : GA D X) :
    normFin D.host.F v ((reindex e e (Formalism.L2.Theta.mt X h)).map (compFin D.host.F D.host.E v)) ≤
      cst D v * GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.finNorm X v h := by
  refine (normFin_le_iff D.host.F v).2 fun i j => ?_
  rw [Matrix.map_apply, reindex_apply, Matrix.submatrix_apply]
  have hfm : Algebra.TensorProduct.map (sndA D.host.F) (AlgHom.id D.host.F D.host.E)
      (Formalism.L2.Theta.mt X h (e.symm i) (e.symm j)) = finMat D.sp.cm.sig X.gram h (e.symm i) (e.symm j) := rfl
  have h1 := absFin_le v (Formalism.L2.Theta.mt X h (e.symm i) (e.symm j))
  rw [hfm] at h1
  have h2 := Finset.sup_le (s := Finset.univ) fun k _ => coordNorm_le_finNorm X v h (e.symm i) (e.symm j) k
  exact h1.trans (mul_le_mul' le_rfl h2)
end GlobalTheory.SquareAgree.FinHeightBound
