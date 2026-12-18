-- Prove2me | solution 1 for GlobalTheory.CombInd.DualComb.induced_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T06:44:44.519674+00:00
-- url     : https://prove2.me/submissions/f6a95d70-6f57-42a9-b613-04026d9bf698

import Mathlib
import Definitions.hex_98.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ImaginaryRootNeZero
import Definitions.hex_c3.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetsOfParOf
import Definitions.hex_70.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPow
import Definitions.hex_53.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelAdd
import Definitions.hex_2c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelNeg
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_40.hex_b3.Def_Development_AbelianVarietyTheory_Statements_HeightBoundStatement_HTBoundSt
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LineModel
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_86.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AltSumMultilinear
import Definitions.hex_d0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArakelovTopUnique
import Definitions.hex_3a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullbackStatement
import Definitions.hex_24.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPowStatement
import Definitions.hex_38.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleModelsOfHtBound
import Definitions.hex_5c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelOfLocMax
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisorStatement
import Definitions.hex_46.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FamilyMetricsSmoothStatement
import Definitions.hex_ef.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetryStatement
import Definitions.hex_d7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicDivisorInducedNeg
import Theorems.hex_05.hex_bc.Thm_GlobalTheory_CombInd_DualComb_expo_neg
import Theorems.hex_d2.hex_e0.Thm_GlobalTheory_CombInd_DualComb_parOf_neg
import Theorems.hex_1b.hex_2b.Thm_GlobalTheory_CombInd_DualComb_divOf_neg
import Theorems.hex_98.hex_26.Thm_GlobalTheory_CombInd_DualComb_lg_neg_step
import Theorems.hex_46.hex_23.Thm_GlobalTheory_CombInd_DualComb_pn_neg_step
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_94.hex_fe.Thm_GlobalTheory_Ex_IntVal_le_chart
import Theorems.hex_9d.hex_ce.Thm_GlobalTheory_FibreSection_le_chart
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_2f.hex_c3.Thm_GlobalTheory_LineNorm_Neg_presents_neg
import Theorems.hex_7a.hex_3d.Thm_GlobalTheory_MatchCoord_le_chart
import Theorems.hex_8b.hex_d4.Thm_GlobalTheory_TrueGeo_OfModel_le_chart
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_80.hex_63.Thm_GlobalTheory_ZH_ThetaLine_le_chart
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueCx
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CombInd GlobalTheory.CombInd.DualComb
namespace GlobalTheory.CombInd.DualComb
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (x : ToroidalCompactificationData s) (Φ : s.Flag) (k : s.Comp) (M : GlobalTheory.TrueGeo.Model (Φ.C k).Y) (m : ℕ+) (R : ℝ) (w : Sym D.host.E →₀ ℤ) (L : GlobalTheory.HermLB M.p), (∀ a ∈ w.support, a.2.1 = some R) → (adlOf (Φ.C k) (metsOf x Φ k) w).Induced M L m 0 → (adlOf (Φ.C k) (metsOf x Φ k) (-w)).Induced M L.dual m 0 := by
  intro D A N j S κ s x Φ k M m R w L _ hL
  obtain ⟨hfin, r, hr, hinf, hv⟩ := hL
  unfold Adl.Induced
  refine ⟨hfin, fun i => (r i)⁻¹, ?_, ?_, ?_⟩
  · show Presents ((m : ℕ) • divOf (Φ.C k) (expo S.Dw (-w))) _ _
    rw [expo_neg, divOf_neg, smul_neg]
    exact GlobalTheory.LineNorm.Neg.presents_neg L.isLB M.j hr
  · intro σ y y' i f hy hi hf
    exact pn_neg_step (Φ.C k) (x.eigMetAt (embOf κ.e σ) (parOf w)) (x.eigMetAt (embOf κ.e σ) (parOf (-w)))
      (by rw [parOf_neg]) (expo S.Dw w) (expo S.Dw (-w)) (expo_neg S.Dw w) m hr y hi
      ((L.φ _).φ (i PUnit.unit) y') (fun f hf => hinf σ y y' i f hy hi hf) f hf
  · intro v ε y yt i h hi
    exact lg_neg_step (Φ.C k) w m hr ε y (OfModel.le_chart M L.B ε y yt h (i := i) hi trivial) (hv v ε y yt i h hi)
end GlobalTheory.CombInd.DualComb
