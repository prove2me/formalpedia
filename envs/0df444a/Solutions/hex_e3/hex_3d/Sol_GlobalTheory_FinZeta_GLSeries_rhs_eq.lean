-- Prove2me | solution 1 for GlobalTheory.FinZeta.GLSeries.rhs_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:09:25.120493+00:00
-- url     : https://prove2.me/submissions/983dbe44-03fc-4a80-a9ff-95cacad23bb6

import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_1b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSubquotientOfSameSphericalHeckeEigenvalues
import Definitions.hex_c2.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSubquotSmIndCongr
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_d3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemCharIdem
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumHeckeEigenvalueGeneratingSeriesGL
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_21.hex_a7.Thm_GlobalTheory_LFun_eulerFac_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix IsDedekindDomain NumberField Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LocGL GlobalTheory.LGrp GlobalTheory.SplitWeil
open scoped Pointwise
open GlobalTheory GlobalTheory.FinZeta GlobalTheory.FinZeta.GLSeries
open GlobalTheory.GLDoubling
namespace GlobalTheory.FinZeta.GLSeries
theorem _root_.solution {q r : ℕ} (hq : 1 < q) (α : Fin r → ℂˣ) (s X : ℂ) (hX : (q : ℂ) ^ (-((r : ℂ) / 2 + s)) = X) :
    lFactor q α (s + 1 / 2) * lFactor q α⁻¹ (s + 1 / 2) * invNormFactor q r s =
      eulerFac (Finset.univ.val.map α) ((q : ℂ) ^ (((r : ℂ) - 1) / 2) * X) *
        eulerFac ((Finset.univ.val.map α).map (·⁻¹)) ((q : ℂ) ^ (((r : ℂ) - 1) / 2) * X) *
          ∏ i ∈ Finset.range r, (1 - (q : ℂ) ^ i * X ^ 2) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have h1 : (q : ℂ) ^ (-(s + 1 / 2)) = (q : ℂ) ^ (((r : ℂ) - 1) / 2) * X := by
    rw [← hX, ← Complex.cpow_add _ _ hq0]
    congr 1
    ring
  have h2 : ∀ i ∈ Finset.Icc 1 r, (q : ℂ) ^ (-(2 * s + (i : ℂ))) = (q : ℂ) ^ (r - i) * X ^ 2 := by
    intro i hi
    obtain ⟨-, hir⟩ := Finset.mem_Icc.1 hi
    rw [← hX, ← Complex.cpow_nat_mul, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ hq0]
    congr 1
    push_cast [Nat.cast_sub hir]
    ring
  have e1 : lFactor q α (s + 1 / 2) = eulerFac (Finset.univ.val.map α) ((q : ℂ) ^ (((r : ℂ) - 1) / 2) * X) := by
    rw [GlobalTheory.GLDoubling.lFactor, h1, eulerFac_map]
  have e2 : lFactor q α⁻¹ (s + 1 / 2) =
      eulerFac ((Finset.univ.val.map α).map (·⁻¹)) ((q : ℂ) ^ (((r : ℂ) - 1) / 2) * X) := by
    rw [Multiset.map_map, GlobalTheory.GLDoubling.lFactor, h1]
    exact (eulerFac_map Finset.univ (fun i => (α i)⁻¹) _).symm
  have e3 : invNormFactor q r s = ∏ i ∈ Finset.range r, (1 - (q : ℂ) ^ i * X ^ 2) := by
    rw [invNormFactor, Finset.prod_congr rfl fun i hi => by rw [h2 i hi]]
    refine Finset.prod_nbij' (fun i => r - i) (fun i => r - i) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      have := Finset.mem_Icc.1 hi
      exact Finset.mem_range.2 (by omega)
    · intro i hi
      have := Finset.mem_range.1 hi
      exact Finset.mem_Icc.2 (by omega)
    · intro i hi
      have := Finset.mem_Icc.1 hi
      show r - (r - i) = i
      omega
    · intro i hi
      have := Finset.mem_range.1 hi
      show r - (r - i) = i
      omega
    · intro i _
      rfl
  rw [e1, e2, e3]
end GlobalTheory.FinZeta.GLSeries
