-- Prove2me | solution 1 for GlobalTheory.ThK.LemF.QuotInv.UnipInv.map_mul_right_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:06:42.002624+00:00
-- url     : https://prove2.me/submissions/d5697aba-5726-4aea-95a7-2e586c54224b

import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_17.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsPowApply
import Definitions.hex_f7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalMeasurable
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_29.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarRightInvariantCompact
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Idem3
import Definitions.hex_7a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalCubeVanishesStatement
import Definitions.hex_c0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentStabilizerRelativelyCompactStatement
import Definitions.hex_ca.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerHaarQuotient
import Theorems.hex_61.hex_76.Thm_GlobalTheory_ThK_LemF_QuotInv_UnipInv_isCompact_stabAt_mat
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_20.hex_c8.Thm_GlobalTheory_CompactRight_map_mul_right_eq_of_mem_compact
import Theorems.hex_b4.hex_c3.Thm_GlobalTheory_HCChar_IsCartanSub_isClosed
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_20.hex_00.Thm_GlobalTheory_T_unipotent_radical_cube_vanishes
import Theorems.hex_8f.hex_c3.Thm_GlobalTheory_T_unipotent_stabilizer_relatively_compact
import Theorems.hex_09.hex_49.Thm_GlobalTheory_ThK_LemF_QuotInv_isClosed_stabAt_vec
import Theorems.hex_0e.hex_cf.Thm_GlobalTheory_UnipHaar_sigma_invol
import Theorems.hex_69.hex_8d.Thm_GlobalTheory_UnitaryAdelicTop_lcsc_UA
import Theorems.hex_1e.hex_81.Thm_PI_VolStabS_sigma_invol
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.LemF.QuotInv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.QuotInv GlobalTheory.ThK.LemF.QuotInv.UnipInv
namespace GlobalTheory.ThK.LemF.QuotInv.UnipInv
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' → ∀ (v : Pl F),
    ∀ μ : Measure (stabAt σ G.V (evFin F v) H.x), μ.IsHaarMeasure →
    ∀ q : stabAt σ G.V (evFin F v) H.x, q.1.1 ∈ unip σ G.V H → Measure.map (· * q) μ = μ := by
  intro F E _ _ _ _ _ σ B b a' G G₁ H H' hC X om om' om₁ om₁' hT _ v μ hμ q hq
  haveI := hμ
  obtain ⟨hTG, hLC, hSC, hT2⟩ := GlobalTheory.UnitaryAdelicTop.lcsc_UA F E σ (b + 2) G.V.J
  haveI := hTG; haveI := hLC; haveI := hSC; haveI := hT2
  haveI : BorelSpace (UA σ G.V.J) := ⟨rfl⟩
  haveI : LocallyCompactSpace (UAtSub σ G.V (evFin F v)) :=
    (isClosed_UAtSub G.V (evFin F v)).isClosedEmbedding_subtypeVal.locallyCompactSpace
  haveI : LocallyCompactSpace (stabAt σ G.V (evFin F v) H.x) :=
    (isClosed_stabAt_vec G.V (evFin F v) H.x).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hnil := GlobalTheory.T.unipotent_radical_cube_vanishes F E σ B (b + 2) b G.V G₁.V H 0 (b + 1) _ _ (GlobalTheory.UnipHaar.sigma_invol hT.base.cm)
    hT.geo.hV hC.hH q.1.1 hq
  obtain ⟨P, hP, hPq⟩ := GlobalTheory.T.unipotent_stabilizer_relatively_compact F E σ (b + 2) G.V v H.x q hnil
  have hCc := isCompact_stabAt_mat F E σ (b + 2) G.V (evFin F v) H.x P hP
  set K := (Subgroup.zpowers q).topologicalClosure with hK
  have hsub : ((Subgroup.zpowers q : Subgroup _) : Set (stabAt σ G.V (evFin F v) H.x)) ⊆
      {g : stabAt σ G.V (evFin F v) H.x | mat g.1.1 ∈ P ∧ mat g.1.1⁻¹ ∈ P} := fun g hg => hPq g hg
  have hKc : IsCompact (K : Set (stabAt σ G.V (evFin F v) H.x)) :=
    hCc.of_isClosed_subset isClosed_closure (closure_minimal hsub hCc.isClosed)
  have hqK : q ∈ K := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers q)
  exact GlobalTheory.CompactRight.map_mul_right_eq_of_mem_compact μ K hKc q hqK
end GlobalTheory.ThK.LemF.QuotInv.UnipInv
