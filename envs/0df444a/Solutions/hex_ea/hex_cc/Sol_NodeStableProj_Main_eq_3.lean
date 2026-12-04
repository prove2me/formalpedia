-- Prove2me | solution 1 for NodeStableProj.Main.eq_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T13:21:55.06515+00:00
-- url     : https://prove2.me/submissions/dd44da22-8c94-4eba-8640-56f1765f58d8

import Theorems.hex_05.hex_08.Thm_NodeStableProj_Main_claim_3_8_of_nonempty
import Theorems.hex_16.hex_2b.Thm_NodeStableProj_Main_svt_detector_privacy
import Theorems.hex_1e.hex_08.Thm_NodeStableProj_Main_proposition_3_7_of_countable

section
open MeasureTheory

namespace NodeStableProj.Dev.Eq3
open NodeStableProj.Main

lemma meas_lap (b : ℝ) (i : ℕ) : Measurable (fun ω : ℕ → unitInterval => lapInv b (ω i)) := by
  have h : Measurable (fun u : unitInterval => lapInv b u) := by
    unfold lapInv
    refine Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const) ?_ ?_
    · exact (Real.measurable_log.comp (measurable_subtype_coe.const_mul 2)).const_mul b
    · exact ((Real.measurable_log.comp
        ((measurable_subtype_coe.const_sub 1).const_mul 2)).const_mul b).neg
  exact h.comp (measurable_pi_apply i)

lemma meas_svt (τ εt : ℝ) (bs : List unitInterval) :
    Measurable (fun ω : ℕ → unitInterval => svtState τ εt ω bs) := by
  unfold svtState
  have key : ∀ (l : List (unitInterval × ℕ)) (g : (ℕ → unitInterval) → ℝ × Bool), Measurable g →
      Measurable (fun ω : ℕ → unitInterval => l.foldl
        (fun (st : ℝ × Bool) (p : unitInterval × ℕ) =>
          if st.2 then st
          else
            let c := st.1 + (p.1 : ℝ)
            (c, decide (τ + lapInv (2 / εt) (ω 0) < c + lapInv (4 / εt) (ω p.2)))) (g ω)) := by
    intro l
    induction l with
    | nil => intro g hg; exact hg
    | cons p l ih =>
      intro g hg
      simp only [List.foldl_cons]
      apply ih
      have h2 : MeasurableSet {ω : ℕ → unitInterval | (g ω).2 = true} :=
        (measurable_snd.comp hg) (measurableSet_singleton true)
      refine Measurable.ite h2 hg ?_
      have hc : Measurable (fun ω => (g ω).1 + (p.1 : ℝ)) := (measurable_fst.comp hg).add_const _
      refine hc.prodMk ?_
      refine measurable_to_bool ?_
      have : (fun ω : ℕ → unitInterval => decide (τ + lapInv (2 / εt) (ω 0) <
          (g ω).1 + (p.1 : ℝ) + lapInv (4 / εt) (ω p.2))) ⁻¹' {true} =
          {ω | τ + lapInv (2 / εt) (ω 0) < (g ω).1 + (p.1 : ℝ) + lapInv (4 / εt) (ω p.2)} := by
        ext ω; simp
      rw [this]
      exact measurableSet_lt ((meas_lap _ _).const_add τ) (hc.add (meas_lap _ _))
  exact key (bs.zipIdx 1) (fun _ => (0, false)) measurable_const

theorem chk_eq_3 (D Dhat : ℕ) (εt : ℝ) (hD : 0 < D) (hDD : D < Dhat) (hεt : 0 < εt)
    (G G' : Graph) (vstar : ℕ) (hGG' : FixedVertexNeighbors G G' vstar)
    (hiso : G.deg vstar = 0) (ω : ℕ → ℝ)
    (hω : Good (((Dhat : ℝ) - D) / 2) G.V.card ω) (δt : ℝ) (hδt : 0 < δt) :
    PFRelease.Indist (projTildeLawFixing D Dhat εt G vstar ω)
      (projTildeLawFixing D Dhat εt G' vstar ω)
      (εt * Real.sqrt (2 * Dhat * Real.log (1 / δt)) +
        Dhat * εt * (Real.exp εt - 1) / (Real.exp εt + 1)) δt := by
  by_cases hne : (G.V.erase vstar).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hV : ∀ (H : Graph), H.V = G.V → H.E = ∅ := by
      intro H hH
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have key : ∀ x ∈ G.V, x = vstar := by
          intro x hx
          by_contra h
          have : x ∈ G.V.erase vstar := Finset.mem_erase.2 ⟨h, hx⟩
          rw [hne] at this; simp at this
        have ha := key a (hH ▸ H.edge_subset _ he a (by simp))
        have hb := key b (hH ▸ H.edge_subset _ he b (by simp))
        exact H.loopless _ he (by simp [ha, hb])
    have hGG : G = G' := by
      apply NodeStableProj.Main.Graph.ext hGG'.1
      rw [hV G rfl, hV G' hGG'.1.symm]
    subst hGG
    intro O _
    have h1 : (1 : ENNReal) ≤ ENNReal.ofReal (Real.exp (εt * Real.sqrt (2 * Dhat * Real.log (1 / δt)) +
        Dhat * εt * (Real.exp εt - 1) / (Real.exp εt + 1))) := by
      rw [ENNReal.one_le_ofReal]
      apply Real.one_le_exp
      have h2 : 0 ≤ Real.exp εt - 1 := by
        have := Real.one_le_exp hεt.le; linarith
      have h3 : 0 < Real.exp εt + 1 := by positivity
      positivity
    have h4 : ∀ x : ENNReal, x ≤ ENNReal.ofReal (Real.exp (εt * Real.sqrt (2 * Dhat * Real.log (1 / δt)) +
        Dhat * εt * (Real.exp εt - 1) / (Real.exp εt + 1))) * x + ENNReal.ofReal δt := by
      intro x
      refine le_trans ?_ le_self_add
      calc x = 1 * x := (one_mul x).symm
        _ ≤ _ := by gcongr
    exact ⟨h4 _, h4 _⟩
  obtain ⟨A, hA, h0, h1⟩ := claim_3_8_of_nonempty D Dhat εt hD hDD hεt G G' vstar hGG' hiso ω hω hne
  have hDP : ∀ _ : ↥(G.V.erase vstar), IsContinualDP (svtMechanism (((D : ℝ) + Dhat) / 2) εt) εt :=
    fun _ => svt_detector_privacy _ εt hεt
  have hM : ∀ (_ : ↥(G.V.erase vstar)) (xs : List unitInterval) (y : Bool),
      MeasurableSet {ω | (svtMechanism (((D : ℝ) + Dhat) / 2) εt).resp ω xs = y} := by
    intro _ xs y
    exact (measurable_snd.comp (meas_svt _ _ xs)) (measurableSet_singleton y)
  have := (proposition_3_7_of_countable
    (fun _ : ↥(G.V.erase vstar) => svtMechanism (((D : ℝ) + Dhat) / 2) εt)
    A Dhat εt hM hDP hA).2 δt hδt
  rw [h0, h1] at this
  exact this

end NodeStableProj.Dev.Eq3
end

theorem solution : type_of% @NodeStableProj.Dev.Eq3.chk_eq_3 := @NodeStableProj.Dev.Eq3.chk_eq_3
