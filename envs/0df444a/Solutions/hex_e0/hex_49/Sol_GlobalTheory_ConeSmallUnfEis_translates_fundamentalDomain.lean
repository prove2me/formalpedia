-- Prove2me | solution 1 for GlobalTheory.ConeSmallUnfEis.translates_fundamentalDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:34:18.717706+00:00
-- url     : https://prove2.me/submissions/4c8bef2e-4262-4997-8595-09b5ebebcf95

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_21.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzOrbitDecayStatement
import Definitions.hex_50.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinAtMinusRhoStatement
import Definitions.hex_1b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariant
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_f3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTopSmul
import Definitions.hex_4a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConeRepresentatives
import Definitions.hex_9c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesRationalInvariant
import Definitions.hex_76.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesMeasurable
import Definitions.hex_11.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedDataIntegralIdentity
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_1e.hex_97.Thm_GlobalTheory_Cartier_IsRegularFn_mul_right_cancel
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_bd.hex_09.Thm_GlobalTheory_LFun_ConjParam_inv_mem
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallUnf
noncomputable section
open GlobalTheory GlobalTheory.ConeSmallUnfEis
open scoped Pointwise ENNReal
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] {μ : Measure G} [μ.IsMulLeftInvariant]
namespace GlobalTheory.ConeSmallUnfEis
theorem _root_.solution {Γ P : Subgroup G} (hP : P ≤ Γ) {T : Set G} [Countable T] (hT : T ⊆ Γ)
    (hrep : ∀ γ ∈ Γ, ∃! t, t ∈ T ∧ γ * t⁻¹ ∈ P) {D : Set G} (hD : IsFundamentalDomain Γ D μ) :
    Pairwise (Function.onFun (AEDisjoint μ) fun t : T => (fun g => t.1⁻¹ * g) ⁻¹' D) ∧
      IsFundamentalDomain P (⋃ t : T, (fun g => t.1⁻¹ * g) ⁻¹' D) μ := by
  let S : G → Set G := fun h => (fun g => h⁻¹ * g) ⁻¹' D
  have hsmul : ∀ δ : Γ, δ • D = S δ.1 := fun δ => by
    ext g; rw [Set.mem_smul_set_iff_inv_smul_mem]; rfl
  have hdisj : ∀ δ δ' : G, δ ∈ Γ → δ' ∈ Γ → δ ≠ δ' → AEDisjoint μ (S δ) (S δ') := by
    intro δ δ' hδ hδ' hne
    have := hD.aedisjoint (show (⟨δ, hδ⟩ : Γ) ≠ ⟨δ', hδ'⟩ from fun h => hne (congrArg Subtype.val h))
    rwa [Function.onFun, hsmul, hsmul] at this
  refine ⟨fun x y hxy => hdisj _ _ (hT x.2) (hT y.2) fun heq => hxy (Subtype.ext heq), ?_⟩
  have hnm : ∀ h, NullMeasurableSet (S h) μ := fun h =>
    hD.nullMeasurableSet.preimage (measurePreserving_mul_left μ h⁻¹).quasiMeasurePreserving
  have hq : ∀ q : P, q • (⋃ t : T, S t.1) = ⋃ t : T, S (q.1 * t.1) := by
    intro q
    rw [Set.smul_set_iUnion]
    refine Set.iUnion_congr fun x => ?_
    ext g
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    show x.1⁻¹ * (q.1⁻¹ * g) ∈ D ↔ (q.1 * x.1)⁻¹ * g ∈ D
    rw [mul_inv_rev, mul_assoc]
  refine { nullMeasurableSet := NullMeasurableSet.iUnion fun x => hnm x.1, ae_covers := ?_, aedisjoint := ?_ }
  · filter_upwards [hD.ae_covers] with g ⟨δ, hδg⟩
    obtain ⟨t, ⟨htT, ht⟩, -⟩ := hrep δ.1⁻¹ (inv_mem δ.2)
    refine ⟨⟨(δ.1⁻¹ * t⁻¹)⁻¹, inv_mem ht⟩, Set.mem_iUnion.2 ⟨⟨t, htT⟩, ?_⟩⟩
    show t⁻¹ * ((δ.1⁻¹ * t⁻¹)⁻¹ * g) ∈ D
    have e : t⁻¹ * ((δ.1⁻¹ * t⁻¹)⁻¹ * g) = δ.1 * g := by group
    rw [e]
    exact hδg
  · intro q q' hqq'
    rw [Function.onFun, hq, hq, AEDisjoint.iUnion_left_iff]
    intro x
    rw [AEDisjoint.iUnion_right_iff]
    intro y
    apply hdisj _ _ (mul_mem (hP q.2) (hT x.2)) (mul_mem (hP q'.2) (hT y.2))
    intro heq
    obtain ⟨t, -, hu⟩ := hrep (q.1 * x.1) (mul_mem (hP q.2) (hT x.2))
    have h1 : x.1 = t := hu _ ⟨x.2, by rw [mul_inv_cancel_right]; exact q.2⟩
    have h2 : y.1 = t := hu _ ⟨y.2, by rw [heq, mul_inv_cancel_right]; exact q'.2⟩
    rw [h1, h2] at heq
    exact hqq' (Subtype.ext (mul_right_cancel heq))
end GlobalTheory.ConeSmallUnfEis
