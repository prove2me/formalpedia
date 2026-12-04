-- Prove2me | solution 1 for GlobalTheory.BigTrdeg.trdeg_of_ratiosFree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:45:48.01926+00:00
-- url     : https://prove2.me/submissions/b2f951e8-5889-4389-8854-b9119c5be56e

import Mathlib
import Definitions.hex_47.hex_0e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveAsm
import Definitions.hex_50.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieUpC
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Definitions.hex_47.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_ESecPfA
import Definitions.hex_3c.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_PhRec
import Definitions.hex_44.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfD
import Definitions.hex_18.hex_6f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_CurvatureStatementHolds
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_dc.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CompSplitRecord
import Definitions.hex_89.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CuspEqZeroOfGenericValues
import Definitions.hex_b3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenFrExAndGenFromTest
import Definitions.hex_e3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CptDifferentiable
import Definitions.hex_4a.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_BoundOfIneqs
import Definitions.hex_f3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsCompactOfDefinite
import Definitions.hex_c6.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_EqZeroOfDetFderivNeZero
import Definitions.hex_33.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsOpenSameModel
import Definitions.hex_52.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExtendByZeroStrictAntiOfPositiveGaps
import Definitions.hex_cf.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_TranscendenceDegreeRatiosCuspFormsComponents
import Theorems.hex_de.hex_6c.Thm_GlobalTheory_BigTrdeg_trdeg_ratios
import Theorems.hex_9f.hex_7a.Thm_GlobalTheory_BigTrdeg_rdU_aeval
import Theorems.hex_f9.hex_6b.Thm_Formalism_L2_Pj_esec_evC_aeval
import Theorems.hex_1e.hex_14.Thm_Formalism_L2_Pj_esec_hom_mem
import Theorems.hex_ae.hex_55.Thm_GlobalTheory_FlagDim_fnFG_fnTrdeg_record
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_08.hex_b6.Thm_GlobalTheory_Reg_genFrEx_and_genFromTest
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BigTrdeg
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
  GlobalTheory.BigRec
variable {D : D7} {T : Top D} (h : LawsP T) {j : ℕ} (hj : InR D j)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
include hj
namespace GlobalTheory.BigTrdeg
theorem _root_.solution (hG : GenFrEx (T.Q.Xo j) T.Q.c) {σ : T.Q.c.F →+* ℂ} (hσ : GoodEmb T.Q.c σ)
    {wL : WeightFamilies.Wt D j} {N : ℕ} (w : Fin N → (recB h.toLawsCore).Cusp j wL)
    (Z : Comp (T.Q.Xo j) T.Q.c) (k : (T.U j σ).Comp)
    (hk : ∀ (u : WeightFamilies.Wt D j) (F : (recB h.toLawsCore).Cusp j u),
      evC hG Z F.1 = 0 ↔ ∀ x ∈ ((T.U j σ).X k).dom, rdU (T.U j σ) F.1 k x = 0)
    (hnd : ReciprocityTheory.ChartRestriction.G.AR.Inst.nd ((T.U j σ).X k) = WeightFamilies.dimY D j)
    (hfree : RatiosFree ((T.U j σ).X k) fun m => rdU (T.U j σ) (w m).1 k) :
    ∃ k₀, evC hG Z (w k₀).1 ≠ 0 ∧ Algebra.trdeg T.Q.c.F (IntermediateField.adjoin T.Q.c.F
      (Set.range fun k => evC hG Z (w k).1 / evC hG Z (w k₀).1)) = WeightFamilies.dimY D j := by
  have hP : T.Q.PinDat := h.toLawsCore.pins.2.2.2
  have htr := (GlobalTheory.FlagDim.fnFG_fnTrdeg_record D T.Q hP j hj).2
  have hΩ0 : Algebra.trdeg T.Q.c.F (Om Z) = (WeightFamilies.dimY D j : Cardinal) := by
    unfold FnTrdeg at htr
    exact htr Z
  obtain ⟨j0, jj, ⟨x0, hx0, hne⟩, hind⟩ := hfree
  have hT : GenFromTest (T.Q.Xo j) T.Q.c hG := (GlobalTheory.Reg.genFrEx_and_genFromTest _ _ _ _ (T.Q.Xo j) T.Q.c).2 hG
  have hv0 : evC hG Z (w j0).1 ≠ 0 := fun h0 => hne ((hk wL (w j0)).mp h0 x0 hx0)
  refine ⟨j0, hv0, ?_⟩
  have hΩ : Algebra.trdeg T.Q.c.F (Om Z) = (ReciprocityTheory.ChartRestriction.G.AR.Inst.nd ((T.U j σ).X k) : Cardinal) := by
    rw [hnd]
    exact hΩ0
  rw [← hnd]
  refine trdeg_ratios σ hΩ (fun m => evC hG Z (w m).1) j0 jj hv0 (fun m x => rdU (T.U j σ) (w m).1 k x)
    ((T.U j σ).X k).dom ?_ hind
  intro d P hP' hPv x hx
  have hmem := esec_hom_mem h hj (fun m => ((w m).1 : T.R j)) (fun m => (w m).2) P hP'
  have hF : evC hG Z (MvPolynomial.aeval (fun m => ((w m).1 : T.R j)) P) = 0 := by
    rw [esec_evC_aeval h hj hG hT Z]
    exact hPv
  have h2 := (hk _ ⟨_, hmem⟩).mp hF x hx
  rw [rdU_aeval (T.U j σ) k hx (h.toLawsCore.unTest j hj σ hσ k ⟨x, hx⟩)] at h2
  exact h2
end GlobalTheory.BigTrdeg
