-- Prove2me | solution 1 for GlobalTheory.MomOne.ChordLaw.exists_formalGroup_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:55:47.517916+00:00
-- url     : https://prove2.me/submissions/05b7460b-95ab-40c2-bcbd-25ac4b3131b8

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_22.hex_f3.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_NodalSeriesPeriods
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Definitions.hex_c2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupAdd
import Theorems.hex_58.hex_67.Thm_GlobalTheory_MomOne_ChordLaw_exists_formalGroup
import Theorems.hex_c2.hex_9d.Thm_GlobalTheory_MomOne_ChordLaw_series_flow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ChordLaw
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.ChordLaw
theorem _root_.solution : ∀ (q : ℕ) [Fact q.Prime] (M : Mdl q), M.Ok → IsAlgebraic ℚ M.W.a₁ → IsAlgebraic ℚ M.W.a₂ → IsAlgebraic ℚ M.W.a₃ → IsAlgebraic ℚ M.W.a₄ → IsAlgebraic ℚ M.W.a₆ → ∃ F : FormalGroup 𝓞_ℂ_[q], (∃ K : IntermediateField ℚ_[q] ℂ_[q], FiniteDimensional ℚ_[q] K ∧ ∀ m : Fin 2 →₀ ℕ, ((MvPowerSeries.coeff m F.toPowerSeries : 𝓞_ℂ_[q]) : ℂ_[q]) ∈ K) ∧ MvPowerSeries.subst (![PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ_[q]) (PowerSeries.map (M.ι : ℂ →+* ℂ_[q]) (tay M.u)), PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ_[q]) (PowerSeries.map (M.ι : ℂ →+* ℂ_[q]) (tay M.u))] : Fin 2 → MvPowerSeries (Fin 2) ℂ_[q]) (MvPowerSeries.map (algebraMap 𝓞_ℂ_[q] ℂ_[q]) F.toPowerSeries) = PowerSeries.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ_[q]) (PowerSeries.map (M.ι : ℂ →+* ℂ_[q]) (tay M.u)) := by
  intro q _ M h b₁ b₂ b₃ b₄ b₆
  obtain ⟨hU, hV, he, hd⟩ := series_flow M h
  obtain ⟨hc, n₁, n₂, n₃, n₄, n₆, -⟩ := h
  let S : Set ℂ_[q] := {M.W.a₁, M.W.a₂, M.W.a₃, M.W.a₄, M.W.a₆}
  let K : IntermediateField ℚ_[q] ℂ_[q] := IntermediateField.adjoin ℚ_[q] S
  have hK : FiniteDimensional ℚ_[q] K := by
    haveI : Finite S := by simp only [S]; infer_instance
    refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
    have : IsAlgebraic ℚ x := by
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    exact (this.extendScalars (algebraMap ℚ ℚ_[q]).injective).isIntegral
  let R : Subring 𝓞_ℂ_[q] := K.toSubring.comap (algebraMap 𝓞_ℂ_[q] ℂ_[q])
  have hO : ∀ x : ℂ_[q], ‖x‖ ≤ 1 → x ∈ 𝓞_ℂ_[q] := fun x hx => by
    rw [PadicComplex.norm_eq_norm] at hx
    rw [PadicComplexInt, Valuation.mem_valuationSubring_iff]
    exact Valued.toNormedField.norm_le_one_iff.1 hx
  have hS : ∀ x ∈ S, x ∈ K := fun x hx => IntermediateField.subset_adjoin _ _ hx
  let W₀ : WeierstrassCurve R :=
    ⟨⟨⟨_, hO _ n₁⟩, hS _ (by simp [S])⟩, ⟨⟨_, hO _ n₂⟩, hS _ (by simp [S])⟩,
      ⟨⟨_, hO _ n₃⟩, hS _ (by simp [S])⟩, ⟨⟨_, hO _ n₄⟩, hS _ (by simp [S])⟩,
      ⟨⟨_, hO _ n₆⟩, hS _ (by simp [S])⟩⟩
  let φ : R →+* ℂ_[q] := (algebraMap 𝓞_ℂ_[q] ℂ_[q]).comp R.subtype
  have hφ : Function.Injective φ := Subtype.val_injective.comp Subtype.val_injective
  have hW : W₀.map φ = M.W := rfl
  obtain ⟨F, hF⟩ := exists_formalGroup φ hφ W₀ (c := M.ι M.c) (by simpa using hc) hU hV
    (hW ▸ he) (hW ▸ hd)
  refine ⟨F.map R.subtype, ⟨K, hK, fun m => (MvPowerSeries.coeff m F.toPowerSeries).2⟩, ?_⟩
  simp only [hat, X_subst] at hF
  exact hF
end GlobalTheory.MomOne.ChordLaw
