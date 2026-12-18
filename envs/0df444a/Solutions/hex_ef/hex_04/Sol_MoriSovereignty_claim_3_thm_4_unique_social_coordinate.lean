-- Prove2me | solution 1 for MoriSovereignty.claim_3_thm_4_unique_social_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:46:23.297636+00:00
-- url     : https://prove2.me/submissions/40f45ba7-ab87-4d4c-8251-5221fbed41d9

import Mathlib
import Definitions.hex_34.hex_f1.Def_MoriSovereignty_Sovereignty
import Definitions.hex_67.hex_11.Def_MoriSovereignty_Savage
import Theorems.hex_d1.hex_e3.Thm_MoriSovereignty_lyapunov_nonatomic_subset
import Theorems.hex_08.hex_6a.Thm_MoriSovereignty_claim_2_thm_4_half_event

namespace MoriSovereignty.T4

open MeasureTheory

/-- the family `π̂ = (π_0, π_1, …, π_n)` indexed by `Option ι` -/
def hatπ {S ι : Type*} [MeasurableSpace S] (π0 : Measure S) (π : ι → Measure S) :
    Option ι → Measure S
  | none => π0
  | some i => π i

theorem hatπ_finite {S ι : Type*} [MeasurableSpace S] (π0 : Measure S) (π : ι → Measure S)
    [IsFiniteMeasure π0] [∀ i, IsFiniteMeasure (π i)] : ∀ k, IsFiniteMeasure (hatπ π0 π k)
  | none => by simp only [hatπ]; infer_instance
  | some i => by simp only [hatπ]; infer_instance

theorem hatπ_nonatomic {S ι : Type*} [MeasurableSpace S] (π0 : Measure S) (π : ι → Measure S)
    (h0 : IsNonatomic π0) (h : ∀ i, IsNonatomic (π i)) : ∀ k, IsNonatomic (hatπ π0 π k)
  | none => h0
  | some i => h i

/-- **Convexity of the range** of a finite nonatomic vector measure (via Lyapunov). -/
theorem convex_events {S κ : Type*} [MeasurableSpace S] [Fintype κ] (ρ : κ → Measure S)
    [∀ k, IsFiniteMeasure (ρ k)] (hρ : ∀ k, IsNonatomic (ρ k)) (E E' : Set S)
    (hE : MeasurableSet E) (hE' : MeasurableSet E') (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∃ F, MeasurableSet F ∧ ∀ k, (ρ k).real F = β * (ρ k).real E + (1 - β) * (ρ k).real E' := by
  obtain ⟨G1, hG1, hG1m, hG1μ⟩ := lyapunov_nonatomic_subset ρ hρ (E \ E') (hE.diff hE') β hβ0 hβ1
  obtain ⟨G2, hG2, hG2m, hG2μ⟩ := lyapunov_nonatomic_subset ρ hρ (E' \ E) (hE'.diff hE) (1 - β)
    (by linarith) (by linarith)
  refine ⟨(E ∩ E' ∪ G1) ∪ G2, ((hE.inter hE').union hG1m).union hG2m, fun k => ?_⟩
  have d1 : Disjoint (E ∩ E') G1 :=
    Set.disjoint_left.2 fun x hx hx' => (hG1 hx').2 hx.2
  have d2 : Disjoint (E ∩ E' ∪ G1) G2 := by
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    rcases hx with hx | hx
    · exact (hG2 hx').2 hx.1
    · exact (hG2 hx').2 (hG1 hx).1
  rw [measureReal_union d2 hG2m, measureReal_union d1 hG1m, hG1μ k, hG2μ k]
  have e1 := measureReal_inter_add_diff (μ := ρ k) (s := E) hE'
  have e2 := measureReal_inter_add_diff (μ := ρ k) (s := E') hE
  rw [Set.inter_comm E' E] at e2
  rw [← e1, ← e2]
  ring

/-- an event to which all the measures of the family give the same probability `p` -/
theorem common_event {S κ : Type*} [MeasurableSpace S] [Fintype κ] (ρ : κ → Measure S)
    [∀ k, IsProbabilityMeasure (ρ k)] (hρ : ∀ k, IsNonatomic (ρ k)) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : ∃ F, MeasurableSet F ∧ ∀ k, (ρ k).real F = p := by
  obtain ⟨F, -, hF, hFμ⟩ := lyapunov_nonatomic_subset ρ hρ Set.univ MeasurableSet.univ p hp0 hp1
  exact ⟨F, hF, fun k => by rw [hFμ k, probReal_univ, mul_one]⟩

/-- **Uniqueness of the social coordinate**, given the conclusion of Claim 2. -/
theorem zhat_unique {S ι : Type*} [MeasurableSpace S] [Fintype ι] (π0 : Measure S)
    (π : ι → Measure S) [IsProbabilityMeasure π0] [∀ i, IsProbabilityMeasure (π i)]
    (h0 : IsNonatomic π0) (h : ∀ i, IsNonatomic (π i))
    (hC2 : ∀ z0 : ℝ, (z0, fun _ : ι => (1 / 2 : ℝ)) ∈ rangeZhat π0 π → z0 = 1 / 2)
    (z : ι → ℝ) (z0 z0' : ℝ) (hz : (z0, z) ∈ rangeZhat π0 π) (hz' : (z0', z) ∈ rangeZhat π0 π) :
    z0 = z0' := by
  obtain ⟨E, hE, h1, h2⟩ := hz
  obtain ⟨E', hE', h1', h2'⟩ := hz'
  haveI := hatπ_finite π0 π
  obtain ⟨F, hF, hFμ⟩ := convex_events (hatπ π0 π) (hatπ_nonatomic π0 π h0 h) E E'ᶜ hE
    hE'.compl (1 / 2) (by norm_num) (by norm_num)
  have hc : ∀ (ν : Measure S) [IsProbabilityMeasure ν], ν.real E'ᶜ = 1 - ν.real E' := by
    intro ν _
    rw [measureReal_compl hE', probReal_univ]
  have key := hC2 (π0.real F) ⟨F, hF, rfl, fun i => ?_⟩
  · have e := hFμ none
    simp only [hatπ] at e
    rw [hc π0, key] at e
    simp only at h1 h1'
    rw [measureReal_def, measureReal_def] at e
    rw [h1, h1']
    linarith
  · have e := hFμ (some i)
    simp only [hatπ] at e
    rw [hc (π i)] at e
    have hzi := h2 i
    have hzi' := h2' i
    simp only at hzi hzi'
    rw [← measureReal_def] at hzi hzi' ⊢
    rw [e]
    rw [← hzi, ← hzi']
    ring

end MoriSovereignty.T4

open MoriSovereignty MoriSovereignty.T4 MeasureTheory

theorem solution {S : Type*} [MeasurableSpace S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, Nontrivial (X i)]
    (r0 : ActPref S X) (u0 : (∀ j, X j) → ℝ) (π0 : Measure S) (h0 : IsSEU r0 u0 π0)
    (r : ι → ActPref S X) (u : ι → (∀ j, X j) → ℝ) (π : ι → Measure S)
    (hr : ∀ i, IsSEU (r i) (u i) (π i))
    (hMI : ∀ i, MutualIndepActs (r i) (π i) i) (hMSI : MinimalSelfInterest r)
    (hRS : RestrictedSovereign r0 r π) :
    ∀ z ∈ rangeZ π, ∃! z0 : ℝ, (z0, z) ∈ rangeZhat π0 π := by
  haveI := h0.1
  haveI : ∀ i, IsProbabilityMeasure (π i) := fun i => (hr i).1
  rintro z ⟨E, hE, hz⟩
  refine ⟨(π0 E).toReal, ⟨E, hE, rfl, hz⟩, fun y hy => ?_⟩
  exact zhat_unique π0 π h0.2.1 (fun i => (hr i).2.1)
    (fun z0 hz0 => claim_2_thm_4_half_event r0 u0 π0 h0 r u π hr hMI hMSI hRS z0 hz0)
    z y _ hy ⟨E, hE, rfl, hz⟩
