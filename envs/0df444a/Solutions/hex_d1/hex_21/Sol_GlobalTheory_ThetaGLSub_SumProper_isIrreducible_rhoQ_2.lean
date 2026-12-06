-- Prove2me | solution 2 for GlobalTheory.ThetaGLSub.SumProper.isIrreducible_rhoQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:20:15.527181+00:00
-- url     : https://prove2.me/submissions/6994bcd1-4ff2-4be2-8374-d01783a94bed

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_81.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSubmoduleChainBoundedStatement
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyCompSideMulEq
import Definitions.hex_cc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSubmoduleSupNeTop
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_ThetaGLSub_SumProper_rhoQ_mk
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL GlobalTheory.ThetaGLSub
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaGLSub GlobalTheory.ThetaGLSub.SumProper
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n m : ℕ}
variable {χ : GL (Fin n) k →* ℂˣ}
namespace GlobalTheory.ThetaGLSub.SumProper
theorem _root_.solution {M : Submodule ℂ (Matrix (Fin n) (Fin m) k → ℂ)} (hM : IsSub χ M)
    (hne : M ≠ SB _) (hmax : ∀ Q, IsSub χ Q → M ≤ Q → Q = M ∨ Q = SB _) :
    (rhoQ M hM.2.2).IsIrreducible := by
  have key : ∀ U : Subrepresentation (rhoQ M hM.2.2),
      IsSub χ ((U.toSubmodule.comap (res M).mkQ).map (SB _).subtype) ∧
        M ≤ (U.toSubmodule.comap (res M).mkQ).map (SB _).subtype := by
    intro U
    have hin : ∀ Φ ∈ M, Φ ∈ (U.toSubmodule.comap (res M).mkQ).map (SB _).subtype := by
      intro Φ hΦ
      refine ⟨⟨Φ, hM.2.1 hΦ⟩, ?_, rfl⟩
      have h0 : (res M).mkQ ⟨Φ, hM.2.1 hΦ⟩ = 0 := (Submodule.Quotient.mk_eq_zero (res M)).2 hΦ
      change (res M).mkQ _ ∈ U.toSubmodule
      rw [h0]; exact U.toSubmodule.zero_mem
    refine ⟨⟨fun z hz => hin z (hM.1 hz), Submodule.map_subtype_le _ _, ?_⟩, hin⟩
    rintro g _ ⟨Ψ, hΨ, rfl⟩
    refine ⟨rhoS k n m g Ψ, ?_, rfl⟩
    change (res M).mkQ Ψ ∈ U.toSubmodule at hΨ
    change (res M).mkQ (rhoS k n m g Ψ) ∈ U.toSubmodule
    rw [← rhoQ_mk M hM.2.2]
    exact U.apply_mem_toSubmodule g hΨ
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => hne ?_⟩, eq_bot_or_eq_top := fun U => ?_ }
  · refine le_antisymm hM.2.1 fun Φ hΦ => ?_
    have h1 : (res M).mkQ ⟨Φ, hΦ⟩ ∈ (⊤ : Subrepresentation (rhoQ M hM.2.2)) := trivial
    rw [← h] at h1
    have h2 : (res M).mkQ ⟨Φ, hΦ⟩ = 0 := h1
    exact (Submodule.Quotient.mk_eq_zero (res M)).1 h2
  · obtain ⟨hQ, hMQ⟩ := key U
    rcases hmax _ hQ hMQ with h | h
    · left
      refine SetLike.ext fun v => ⟨fun hv => ?_, fun hv => ?_⟩
      · obtain ⟨Φ, rfl⟩ := Submodule.mkQ_surjective (res M) v
        have h3 : (Φ : Matrix (Fin n) (Fin m) k → ℂ) ∈ (U.toSubmodule.comap (res M).mkQ).map (SB _).subtype :=
          ⟨Φ, hv, rfl⟩
        rw [h] at h3
        show (res M).mkQ Φ = 0
        exact (Submodule.Quotient.mk_eq_zero (res M)).2 h3
      · have h4 : v = 0 := hv
        rw [h4]
        exact U.toSubmodule.zero_mem
    · right
      refine SetLike.ext fun v => ⟨fun _ => trivial, fun _ => ?_⟩
      obtain ⟨Φ, rfl⟩ := Submodule.mkQ_surjective (res M) v
      have h3 : (Φ : Matrix (Fin n) (Fin m) k → ℂ) ∈ (U.toSubmodule.comap (res M).mkQ).map (SB _).subtype := by
        rw [h]; exact Φ.2
      obtain ⟨Ψ, hΨ, hΨΦ⟩ := h3
      have : Ψ = Φ := Subtype.ext hΨΦ
      rw [← this]
      exact hΨ
end GlobalTheory.ThetaGLSub.SumProper
