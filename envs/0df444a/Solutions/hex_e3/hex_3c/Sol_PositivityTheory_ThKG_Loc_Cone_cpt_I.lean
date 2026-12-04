-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.cpt_I
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:58:54.853587+00:00
-- url     : https://prove2.me/submissions/4aa7705e-7774-4b87-b173-0096776bec94

import Definitions.hex_45.hex_45.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ExtendByZeroOnSubsetApplyCoe
import Definitions.hex_5c.hex_9e.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_FubTate
import Definitions.hex_d2.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OrdLEqNegLog
import Definitions.hex_a6.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormCmExtensionSplitPlaceEqZpow
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_f2.hex_ea.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ContinuousFc
import Theorems.hex_56.hex_74.Thm_PositivityTheory_ThKG_Loc_Cone_isOpen_UI
import Theorems.hex_89.hex_33.Thm_PositivityTheory_ThKG_Loc_Cone_sysI
import Theorems.hex_2b.hex_31.Thm_PositivityTheory_ThKG_Loc_Cone_inf_of_part
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a7.hex_da.Thm_GlobalTheory_IntegralFinAdele_integral_finiteAdele_properties
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_d4.hex_84.Thm_GlobalTheory_LFun_continuous_extZero
import Theorems.hex_95.hex_d3.Thm_GlobalTheory_LFun_continuous_finAdEquiv_symm
import Theorems.hex_62.hex_6c.Thm_GlobalTheory_LFun_finTens_extZero
import Theorems.hex_66.hex_a4.Thm_GlobalTheory_LFun_infTens_extZero
import Theorems.hex_fc.hex_de.Thm_GlobalTheory_LFun_tens_ext
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_b6.hex_ef.Thm_GlobalTheory_UnitarySwap_SelfDual_add
import Theorems.hex_26.hex_99.Thm_GlobalTheory_UnitarySwap_SelfDual_inter
import Theorems.hex_42.hex_89.Thm_PositivityTheory_ThKG_Fub_Sys_closed
import Theorems.hex_8d.hex_ba.Thm_PositivityTheory_ThKG_Fub_Sys_prod
import Theorems.hex_36.hex_4d.Thm_PositivityTheory_ThKG_Loc_Cone_Gd_add
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKG.Fub GlobalTheory.Doubling
attribute [local instance] ae_ring ae_smul ae_t2 ae_lc ae_sc
attribute [local instance] id_lc id_sc id_borel
namespace PositivityTheory.ThKG.Loc.Cone
theorem _root_.solution {a : AE F E} (ha : a * a = a) (h0 : infTens F E a = 0) :
    IsCompact ((part PI ⊤ a : Set (AE F E)ˣ) ∩ UI F E) := by
  let j : FiniteAdeleRing (𝓞 E) E → AE F E := fun y => 1 - extZero F E 1 + extZero F E ((finAdEquiv F E).symm y)
  have hj : Continuous j := continuous_const.add (continuous_extZero.comp continuous_finAdEquiv_symm)
  have hS := (GlobalTheory.IntegralFinAdele.integral_finiteAdele_properties E).1.image hj
  have hc := hS.prod (hS.image MulOpposite.continuous_op)
  have key : ∀ l ∈ (part PI ⊤ a : Set (AE F E)ˣ) ∩ UI F E, ∃ y, (∀ w, y w ∈ HeightOneSpectrum.adicCompletionIntegers E w) ∧
      j y = (l : AE F E) := fun l hl => ⟨fc F E l, fun w => (hl.2 w).le, tens_ext
        (by rw [inf_of_part ha h0 hl.1, map_add, map_sub, map_one, infTens_extZero, infTens_extZero, sub_zero, add_zero])
        (by rw [map_add, map_sub, map_one, finTens_extZero, finTens_extZero, sub_self, zero_add]
            exact (finAdEquiv F E).symm_apply_apply _)⟩
  refine (Units.isClosedEmbedding_embedProduct.isCompact_preimage hc).of_isClosed_subset
    ((sysI.closed ha).inter ((UI F E).isClosed_of_isOpen isOpen_UI)) fun l hl => ⟨key l hl, _, key l⁻¹
      ⟨Subgroup.inv_mem _ hl.1, (UI F E).inv_mem hl.2⟩, rfl⟩
end PositivityTheory.ThKG.Loc.Cone
