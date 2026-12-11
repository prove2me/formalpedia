-- Prove2me | solution 2 for Mata2024.Bridges.switchFirstPrefixEventTransfer
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T21:40:42.645611+00:00
-- url     : https://prove2.me/submissions/8be01d87-de3e-4b3b-a6d0-2080f0a2250d

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (t : ℝ≥0) (G : Set (ℝ≥0→ℝ)) (hG : MeasurableSet G)
    (h : ∀ᵐ ω ∂S.Pmap i, t < S.hold 0 ω → S.driver (0,i) ω ∈ G) :
    ∀ᵐ ω ∂S.Psingle i, (fun s => (S.single i).X s ω) ∈ G := by
  obtain ⟨-, -, h3, -, h5, -, hae, h8, -, h10, -, h12, -⟩ := hS
  obtain ⟨-, hPm, -, hex, -⟩ := h3 i
  have hXm : Measurable (fun ω s => (S.single i).X s ω) :=
    measurable_pi_lambda _ (fun s => ((S.single i).adapted s).mono ((S.Fsingle i).le s) le_rfl)
  have hDm : Measurable (S.driver (0,i)) := h5 0 i
  rw [ae_iff]
  have e1 : S.Psingle i {ω | ¬ (fun s => (S.single i).X s ω) ∈ G} =
      S.Pmap i {ω | ¬ S.driver (0,i) ω ∈ G} := by
    have := congrArg (fun μ : Measure (ℝ≥0 → ℝ) => μ Gᶜ) (h10 i 0 i)
    rw [Measure.map_apply hDm hG.compl, Measure.map_apply hXm hG.compl] at this
    exact this.symm
  rw [e1]
  have hind := (h12 i).2.2.2
  have hDH : S.Pmap i ({ω | ¬ S.driver (0,i) ω ∈ G} ∩ {ω | t < S.hold 0 ω}) = 0 := by
    rw [ae_iff] at h
    apply measure_mono_null _ h
    intro ω hω hc
    exact hω.1 (hc hω.2)
  have hprod := (ProbabilityTheory.Indep_iff _ _ _).mp hind
    {ω | ¬ S.driver (0,i) ω ∈ G} {ω | t < S.hold 0 ω}
    (by refine ⟨_, ((measurable_pi_apply (0,i)).comp measurable_fst) hG.compl, rfl⟩)
    (by refine ⟨{p | t < p.2 0}, measurableSet_lt measurable_const ((measurable_pi_apply 0).comp measurable_snd), rfl⟩)
  have hHpos : S.Pmap i {ω | t < S.hold 0 ω} ≠ 0 := by
    obtain ⟨k, hk, hkpos⟩ : ∃ k ∈ Finset.univ.filter (fun j => j ≠ i), 0 < S.rate i k := by
      by_contra hc
      push_neg at hc
      have : exitRate S i ≤ 0 := Finset.sum_nonpos hc
      linarith
    have hki : i ≠ k := (Finset.mem_filter.mp hk).2.symm
    have h8' := h8 i 0 i k hki t univ MeasurableSet.univ
    have hS0 : S.Pmap i {ω | chainHistory S 0 ω ∈ univ ∧ S.state 0 ω = i} ≠ 0 := by
      intro h0
      have hn : S.Pmap i {ω | ¬ S.state 0 ω = i} = 0 := ae_iff.mp ((hae i).mono (fun ω h => h.1))
      have hu : S.Pmap i univ = 0 := by
        apply measure_mono_null _ (measure_union_null h0 hn)
        intro ω _
        by_cases hω : S.state 0 ω = i
        · exact Or.inl ⟨mem_univ _, hω⟩
        · exact Or.inr hω
      haveI := hPm
      rw [measure_univ] at hu
      exact one_ne_zero hu
    have hc : ENNReal.ofReal (S.rate i k / exitRate S i * Real.exp (-exitRate S i * (t:ℝ))) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact mul_pos (div_pos hkpos hex) (Real.exp_pos _)
    intro hH0
    have hz := h8'.symm.trans (measure_mono_null (fun ω h => h.2.2.2) hH0)
    exact (mul_eq_zero.mp hz).elim hS0 hc
  rw [hprod] at hDH
  exact (mul_eq_zero.mp hDH).resolve_right hHpos
