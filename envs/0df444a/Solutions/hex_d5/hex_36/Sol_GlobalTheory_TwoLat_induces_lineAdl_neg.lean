-- Prove2me | solution 1 for GlobalTheory.TwoLat.induces_lineAdl_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T06:48:30.061625+00:00
-- url     : https://prove2.me/submissions/b44ce62c-5ab3-4615-95be-8b1339a03e0f

import Mathlib
import Definitions.hex_34.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFlagged
import Definitions.hex_57.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleSectionLiftsMetric
import Definitions.hex_68.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLineBundleInducedArith
import Definitions.hex_74.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleMetricSetupStatement
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_d7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicDivisorInducedNeg
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_a0.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LgOfSingleNegOneEqNegStatement
import Definitions.hex_4d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverInducesDualLineBundle
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_34.hex_b1.Thm_GlobalTheory_Adopt_lgOf_single_neg_one_eq_neg
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_1b.hex_2b.Thm_GlobalTheory_CombInd_DualComb_divOf_neg
import Theorems.hex_05.hex_bc.Thm_GlobalTheory_CombInd_DualComb_expo_neg
import Theorems.hex_d2.hex_e0.Thm_GlobalTheory_CombInd_DualComb_parOf_neg
import Theorems.hex_d8.hex_84.Thm_GlobalTheory_CoverNorm_Norms_dual
import Theorems.hex_2a.hex_ed.Thm_GlobalTheory_HTMap_FP_Full_at
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_c6.hex_ea.Thm_GlobalTheory_Mean4O_Cover_induces_dual
import Theorems.hex_00.hex_98.Thm_GlobalTheory_Mean4O_ReadsProj_HalfWeight_dual
import Theorems.hex_fa.hex_fa.Thm_GlobalTheory_Mean4O_Setup_CoreWith_hm_eq
import Theorems.hex_87.hex_99.Thm_GlobalTheory_Mean4O_pn_met_mul_neg
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_bd.hex_0f.Thm_GlobalTheory_T_lgOf_single_neg_one_eq_neg
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_49.hex_16.Thm_GradedLogInvariants_GlobalTheory_CompanionTheory_GradedInv_divOf_neg
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TwoLat
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwoLat
open GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4
namespace GlobalTheory.TwoLat
theorem _root_.solution : ∀ (D : D7) (O : Setup D), O.Core → ∀ (R : ℝ) (c : O.s.Comp) (V : Cover (O.var c))
    (st : ((D.host.E →+* ℂ) × ℕ) ⊕ ℕ) (L : HermLB V.p), V.Induces (lineAdl O R c st 1) L 1 →
    V.Induces (lineAdl O R c st (-1)) L.dual 1 := by
  intro D O hO R c V st L h
  obtain ⟨x, P, hC⟩ := hO
  have hex : expo O.S.Dw (Finsupp.single (ArIn.ind ∅, some R, st) (-1)) =
      -expo O.S.Dw (Finsupp.single (ArIn.ind ∅, some R, st) 1) := by
    rw [Finsupp.single_neg, GlobalTheory.CombInd.DualComb.expo_neg]
  have hpar : parOf (Finsupp.single (ArIn.ind ∅, some R, st) (-1 : ℤ)) =
      parOf (Finsupp.single (ArIn.ind ∅, some R, st) (1 : ℤ)) := by
    rw [Finsupp.single_neg, GlobalTheory.CombInd.DualComb.parOf_neg]
  refine V.induces_dual _ _ L ?_ rfl rfl ?_ ?_ h
  · show divOf _ (expo _ _) = -divOf _ (expo _ _)
    rw [hex, GlobalTheory.CombInd.DualComb.divOf_neg]
  · intro σ y f hf
    show (cxSt _).pn _ σ _ (O.met.hm c (parOf _) σ _) _ y * (cxSt _).pn _ σ _ (O.met.hm c (parOf _) σ _) _ y = 1
    rw [hC.hm_eq, hpar]
    show (cxSt _).pn _ σ _ ((O.Φ.C c).met (x.eigMetAt (embOf O.κ.e σ) _) _) _ y *
      (cxSt _).pn _ σ _ ((O.Φ.C c).met (x.eigMetAt (embOf O.κ.e σ) _) _) _ y = 1
    revert hf
    generalize expo O.S.Dw (Finsupp.single (ArIn.ind ∅, some R, st) (-1)) = n' at hex ⊢
    subst hex
    intro hf
    exact pn_met_mul_neg _ _ hf
  · intro v e y
    exact GlobalTheory.T.lgOf_single_neg_one_eq_neg (O.Φ.C c) (ArIn.ind ∅, some R, st) v e y
end GlobalTheory.TwoLat
