-- Prove2me | solution 2 for GlobalTheory.SeeConjGroup.CoefRead.coef_read
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:38:25.930789+00:00
-- url     : https://prove2.me/submissions/66daed9c-6965-49dc-aef4-6a52912190c2

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagGLConjApply
import Definitions.hex_c9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelPlacesNotIsConjPlaceRealDat
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BSlotD
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NatCastKPZero
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianFormDualFlagEqReducedFrameCoordinates
import Theorems.hex_49.hex_54.Thm_GlobalTheory_SeeConjGroup_CoefRead_flagV_mem
import Theorems.hex_d3.hex_03.Thm_GlobalTheory_SeeConjGroup_CoefRead_memLf
import Theorems.hex_8b.hex_bf.Thm_GlobalTheory_SeeConjGroup_CoefRead_second
import Theorems.hex_66.hex_e9.Thm_GlobalTheory_SeeConjGroup_CoefRead_Rc_flag
import Theorems.hex_42.hex_da.Thm_GlobalTheory_SeeConjGroup_CoefRead_key_gen
import Theorems.hex_72.hex_a6.Thm_GlobalTheory_SeeConjGroup_CoefRead_read_gen
import Theorems.hex_f6.hex_ee.Thm_GlobalTheory_SeeConjGroup_CoefRead_resS_natCast
import Theorems.hex_df.hex_c5.Thm_GlobalTheory_SeeConjGroup_CoefRead_redV_of
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_22.hex_7d.Thm_Formalism_L2_SG_Pf_BunEx_Unip_mL_dvd
import Theorems.hex_38.hex_7d.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_int
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
open GlobalTheory.SeeConjGroup Formalism.L2.SG.HidaSetting
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.SeeConjGroup GlobalTheory.SeeConjGroup.CoefRead
open Classical
set_option maxHeartbeats 1000000
open Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.BunEx.Unip
namespace GlobalTheory.SeeConjGroup.CoefRead
theorem _root_.solution : ∀ {D : D7} (g : ℕ) (e0 f0 : Fin D.R.rS → VA (II D)) (z0 : VA (II D)) (bw bwd : Fin D.R.k → VA (II D)) (ew : EAf D), Formalism.L2.SG.Pf.BunEx.Unip.FH (II D) g e0 f0 z0 bw bwd ew → ∀ (β : GL (Fin (Yc D 0).rank) (EAf D)) (PP : Pl D.host.E) (w : Bool), IsFrame β (II D).L → LocAt g e0 f0 z0 bw bwd ew β PP w → ∀ u ∈ (II D).Lf, (∀ p (h1 : hA (II D) (flagV D.R.rS D.R.k (Yc D 0).rank f0 e0 (dualOrRevBasis w bw bwd) (-z0) p) u ∈ Formalism.L2.Herm.intAf D.host.F D.host.E), resS D.host.F PP ⟨_, h1⟩ = redV β PP u p) ∧ (∀ i (h1 : hA (II D) ((if w then bw else bwd) i) u ∈ Formalism.L2.Herm.intAf D.host.F D.host.E), resS D.host.F PP ⟨_, h1⟩ = 0) := by
  intro D g e0 f0 z0 bw bwd ew hF β PP w hβ hL u hu
  refine ⟨fun p h1 => ?_, fun i h1 => second hF hL u i h1⟩
  have hint : ∀ v ∈ (II D).Lf, ∀ j, ((β⁻¹).val *ᵥ v) j ∈
      Formalism.L2.Herm.intAf D.host.F D.host.E :=
    fun v hv => (hβ v).1 ((memLf D v).1 hv)
  have hexp := Formalism.L2.SG.Pf.BunEx.Unip.exp hF u hu
  obtain ⟨z, hz, hzm⟩ := Formalism.L2.SG.Pf.BunEx.Unip.mL_dvd (dvd_refl g) _ hexp
  have hu' := sub_eq_iff_eq_add'.1 hzm
  rw [Rc_flag e0 f0 z0 bw bwd w u] at hu'
  have hred := hL.2.2.2
  have hsD : ∀ i, dualOrRevBasis w bw bwd i ∈ (II D).Lf := by
    intro i; cases w
    · exact (hF.mem.2.2 _).1
    · exact (hF.mem.2.2 _).2
  have hDv : ∀ q, flagV D.R.rS D.R.k (Yc D 0).rank f0 e0 (dualOrRevBasis w bw bwd) (-z0) q ∈ (II D).Lf :=
    fun q => flagV_mem ((II D).Lf : Set (VA (II D))) (zero_mem _) (fun a => (hF.mem.1 a).2) (fun a => (hF.mem.1 a).1)
      hsD (neg_mem hF.mem.2.1) q
  have ho : ∀ i, (if w then bwd else bw) i ∈ (II D).Lf := by
    intro i; cases w
    · exact (hF.mem.2.2 _).1
    · exact (hF.mem.2.2 _).2
  have hoD : ∀ i, (if w then bw else bwd) i ∈ (II D).Lf := by
    intro i; cases w
    · exact (hF.mem.2.2 _).2
    · exact (hF.mem.2.2 _).1
  have hC : ∀ q, hA (II D) (flagV D.R.rS D.R.k (Yc D 0).rank f0 e0 (dualOrRevBasis w bw bwd) (-z0) q) u ∈
      Formalism.L2.Herm.intAf D.host.F D.host.E := fun q => hA_int (II D) (hDv q) hu
  have hCo : ∀ i, hA (II D) ((if w then bw else bwd) i) u ∈ Formalism.L2.Herm.intAf D.host.F D.host.E :=
    fun i => hA_int (II D) (hoD i) hu
  have hGi : ∀ q, ((β⁻¹).val *ᵥ
      flagV D.R.rS D.R.k (Yc D 0).rank e0 f0 (basisOrRevDual w bw bwd) z0 q) p ∈ Formalism.L2.Herm.intAf D.host.F D.host.E :=
    fun q => (hred p q).fst
  have hoi : ∀ i, ((β⁻¹).val *ᵥ (if w then bwd else bw) i) p ∈
      Formalism.L2.Herm.intAf D.host.F D.host.E := fun i => hint _ (ho i) p
  have hzi := hint z hz p
  have hui := hint u hu p
  have hgI : ((g : ℕ) : (II D).E ⊗[(II D).F] Af (II D).F) ∈ Formalism.L2.Herm.intAf D.host.F D.host.E := natCast_mem _ g
  have key := key_gen (Formalism.L2.Herm.intAf D.host.F D.host.E) (β⁻¹).val u _ _ _ _ _ z hu' p hui hC hGi hCo hoi hgI hzi
  have hgc : (⟨_, hgI⟩ : Formalism.L2.Herm.intAf D.host.F D.host.E) = (g : Formalism.L2.Herm.intAf D.host.F D.host.E) := Subtype.ext (by push_cast; rfl)
  rw [hgc] at key
  have hg0 : resS D.host.F PP ⟨_, hgI⟩ = 0 := by
    rw [hgc]; exact resS_natCast PP g hL.1
  have hδ : ∀ q, resS D.host.F PP ⟨_, hGi q⟩ = if p = q then 1 else 0 := fun q => (hred p q).snd
  have hfin := read_gen (Formalism.L2.Herm.intAf D.host.F D.host.E) (resS D.host.F PP) (β⁻¹).val u _ _ _ _ _ z hu' p hui hC hGi
    hCo hoi hgI hzi hδ (fun i => second hF hL u i (hCo i)) hg0
  have hR := redV_of β PP u p hui
  rw [hR]
  exact hfin
end GlobalTheory.SeeConjGroup.CoefRead
