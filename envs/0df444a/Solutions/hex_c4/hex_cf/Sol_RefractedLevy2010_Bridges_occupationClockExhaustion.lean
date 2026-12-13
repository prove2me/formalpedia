-- Prove2me | solution 1 for RefractedLevy2010.Bridges.occupationClockExhaustion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:10:16.715404+00:00
-- url     : https://prove2.me/submissions/4d247f68-13f9-49d9-ba1d-e5c57f8bbaf8

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℝ≥0 → Ω → ℝ) (hU : Measurable (Function.uncurry U)) (q : ℝ)
    (Tn : ℕ → Ω → ℝ≥0∞) (T : Ω → ℝ≥0∞)
    (hTm : ∀ n, Measurable (Tn n)) (hMonoT : Monotone Tn)
    (hSup : ∀ ω, (⨆ n, Tn n ω) = T ω)
    (B : Set ℝ) (hB : MeasurableSet B) :
    Tendsto (fun n => occupation P U q (Tn n) B) atTop (𝓝 (occupation P U q T B)) := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  let F (n : ℕ) (ω : Ω) (t : ℝ) :=
    if U t.toNNReal ω ∈ B ∧ ENNReal.ofReal t < Tn n ω
    then ENNReal.ofReal (Real.exp (-q*t)) else 0
  let G (ω : Ω) (t : ℝ) :=
    if U t.toNNReal ω ∈ B ∧ ENNReal.ofReal t < T ω
    then ENNReal.ofReal (Real.exp (-q*t)) else 0
  have hF (n : ℕ) : Measurable (fun z : Ω × ℝ => F n z.1 z.2) := by
    exact (((measurable_const.mul measurable_snd).exp).ennreal_ofReal).ite
      ((hB.preimage (hU.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst))).inter
        (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) ((hTm n).comp measurable_fst)))
      measurable_const
  have hfm (n : ℕ) (ω : Ω) : Measurable (F n ω) :=
    (hF n).comp (measurable_const.prodMk measurable_id)
  have hMono (ω : Ω) : Monotone (fun n => F n ω) := by
    intro i j hij t
    by_cases H : U t.toNNReal ω ∈ B ∧ ENNReal.ofReal t < Tn i ω
    · have H' := H.2.trans_le (hMonoT hij ω)
      exact le_of_eq ((if_pos H).trans (if_pos ⟨H.1,H'⟩).symm)
    · exact le_trans (le_of_eq (if_neg H)) bot_le
  have hInner (ω : Ω) : (⨆ n, ∫⁻ t,F n ω t ∂ν) = ∫⁻ t,G ω t ∂ν := by
    rw [← lintegral_iSup (fun n => hfm n ω) (hMono ω)]
    apply lintegral_congr
    intro t
    by_cases H : U t.toNNReal ω ∈ B ∧ ENNReal.ofReal t < T ω
    · have HH : ENNReal.ofReal t < ⨆ n,Tn n ω := (hSup ω).symm ▸ H.2
      obtain ⟨i,hi⟩ := lt_iSup_iff.mp HH
      rw [show G ω t = _ from if_pos H]
      apply le_antisymm
      · apply iSup_le
        intro n
        dsimp only [F]
        split <;> simp
      · exact (le_of_eq (show F i ω t = _ from if_pos ⟨H.1,hi⟩).symm).trans (le_iSup (fun n => F n ω t) i)
    · rw [show G ω t = _ from if_neg H]
      apply le_antisymm _ bot_le
      apply iSup_le
      intro n
      have hn : ¬ (U t.toNNReal ω ∈ B ∧ ENNReal.ofReal t < Tn n ω) := fun HH =>
        H ⟨HH.1,HH.2.trans_le ((le_iSup (fun i => Tn i ω) n).trans (hSup ω).le)⟩
      exact le_of_eq (if_neg hn)
  have hM : Monotone (fun n ω => ∫⁻ t,F n ω t ∂ν) := fun i j hij ω => lintegral_mono (hMono ω hij)
  have hAll : (⨆ n, ∫⁻ ω, (∫⁻ t,F n ω t ∂ν) ∂P) = ∫⁻ ω, (∫⁻ t,G ω t ∂ν) ∂P := by
    rw [← lintegral_iSup (fun n => (hF n).lintegral_prod_right') hM]
    exact lintegral_congr hInner
  change Tendsto (fun n => ∫⁻ ω, (∫⁻ t,F n ω t ∂ν) ∂P) atTop (𝓝 (∫⁻ ω, (∫⁻ t,G ω t ∂ν) ∂P))
  rw [← hAll]
  exact tendsto_atTop_iSup (fun i j hij => lintegral_mono (hM hij))
