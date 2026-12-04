-- Prove2me | solution 1 for PositivityTheory.RgFd.kmapZero_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:24:45.405311+00:00
-- url     : https://prove2.me/submissions/f916ac7e-1301-4dd4-9dcc-35857b346338

import Definitions.hex_ab.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_HlamStable
import Definitions.hex_17.hex_ab.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DiscreteSeriesSU_GapInv
import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_1a.hex_93.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumInj
import Definitions.hex_5b.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumA
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_d0.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousTorepK
import Definitions.hex_32.hex_9c.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_KTypeRanges_KmapZero
import Theorems.hex_43.hex_20.Thm_P2M_PositivityTheory_RgFd_sigLam_coe__ac84c4568682
import Theorems.hex_30.hex_92.Thm_PositivityTheory_RgFd_isKTypeOf_range
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_56.hex_2f.Thm_Formalism_GaloisIrreducibility_irred
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_79.hex_71.Thm_PositivityTheory_DiscreteSeriesGap_GapInv_lowKMultOne_dec
import Theorems.hex_9c.hex_30.Thm_ReciprocityTheory_ChartRestriction_DS_datumEmbedding_mem_Hlam
import Theorems.hex_48.hex_f8.Thm_ReciprocityTheory_ChartRestriction_DS_mir_isHCParam_iff
import Theorems.hex_cd.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_rightRegular_datumEmbedding
import Theorems.hex_fb.hex_82.Thm_ReciprocityTheory_ChartRestriction_DS_uniformisationL2_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgFd
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
namespace PositivityTheory.RgFd
theorem _root_.solution (hS : HlamStable) : KmapZero := by
  intro n ε lam T Ψ hl hP hDS B hB hr horth
  have hw : T.w ≠ 0 := fun h => by
    have h1 := T.w_norm
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  rcases T.irred (LinearMap.ker B) (fun k v hv => by
      rw [LinearMap.mem_ker] at hv ⊢
      show B (T.op k v) = 0
      rw [hB, hv, map_zero]) with h0 | h0
  swap
  · exact LinearMap.ker_eq_top.1 h0
  have hBinj : Function.Injective B := LinearMap.ker_eq_bot.1 h0
  let j' : T.V →ₗ[ℂ] Hlam ε Ψ T.w :=
    { toFun := fun v => ⟨uniformisationL2 ε Ψ T.w v, datumEmbedding_mem_Hlam hP v⟩
      map_add' := fun v v' => Subtype.ext (datumEmbedding_add hP T.w v v')
      map_smul' := fun c v => Subtype.ext (datumEmbedding_smul hP T.w c v) }
  let B' : T.V →ₗ[ℂ] Hlam ε Ψ T.w := B.codRestrict (Hlam ε Ψ T.w) hr
  have hj'inj : Function.Injective j' := fun a b h =>
    uniformisationL2_injective hP hw (congrArg Subtype.val h)
  have hB'inj : Function.Injective B' := fun a b h => hBinj (congrArg Subtype.val h)
  have hjint : ∀ (k : KG ε) (v : T.V), j' (T.op k v) = sigLam ε Ψ T.w (toMK k) (j' v) := by
    intro k v
    refine Subtype.ext ?_
    rw [sigLam_coe' hS hP (show toMK k ∈ UJset ε from k.1.2)]
    exact (rightRegular_datumEmbedding hP T.w v k).symm
  have hBint : ∀ (k : KG ε) (v : T.V), B' (T.op k v) = sigLam ε Ψ T.w (toMK k) (B' v) := by
    intro k v
    refine Subtype.ext ?_
    rw [sigLam_coe' hS hP (show toMK k ∈ UJset ε from k.1.2)]
    exact hB k v
  have hEq := PositivityTheory.DiscreteSeriesGap.GapInv.lowKMultOne_dec n ε lam (Hlam ε Ψ T.w) (sigLam ε Ψ T.w)
    ((mir_isHCParam_iff lam).2 hl) hDS _ _ (isKTypeOf_range B' hB'inj hBint) (isKTypeOf_range j' hj'inj hjint)
  refine LinearMap.ext fun v => ?_
  have hmem : B' v ∈ (⊤ : Submodule ℂ T.V).map j' := by
    rw [← hEq]
    exact Submodule.mem_map_of_mem Submodule.mem_top
  obtain ⟨u, -, hu⟩ := hmem
  have hu' : uniformisationL2 ε Ψ T.w u = B v := congrArg Subtype.val hu
  have h2 := horth u v
  rw [hu'] at h2
  rw [LinearMap.zero_apply]
  exact inner_self_eq_zero.1 h2
end PositivityTheory.RgFd
