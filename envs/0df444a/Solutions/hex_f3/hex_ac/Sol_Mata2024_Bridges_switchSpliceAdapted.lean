-- Prove2me | solution 1 for Mata2024.Bridges.switchSpliceAdapted
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:59:19.699401+00:00
-- url     : https://prove2.me/submissions/00e7cf62-10a2-4da7-a3b6-4c0608c3f542

import Theorems.hex_5d.hex_69.Thm_Mata2024_Bridges_adaptedObservedSuffixPolicy
import Theorems.hex_32.hex_a4.Thm_Mata2024_Bridges_switchEpochStoppingTime
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω E U : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSpace U] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (V : E→ℝ≥0×U→ℝ×E) (hmV : ∀ j, Measurable (V j)) (Ξ : Ω→U) (hmΞ : Measurable Ξ)
    (hShift : ∀ j, ∀ᵐ ω ∂S.Pmap i, S.state 1 ω = j → ∀ t,
      V j (t,Ξ ω) = (S.X (S.hold 0 ω+t) ω-S.X (S.hold 0 ω) ω,S.H (S.hold 0 ω+t) ω))
    (O : ℝ≥0→Ω→ℝ) (hmO : Adapted (S.Fmap i) O)
    (l y : Ω→ℝ)
    (hHead : Adapted (S.Fmap i) (fun t ω => if S.hold 0 ω ≤ t then (l ω,y ω,S.state 1 ω) else (0,0,i)))
    (K : E→ℝ→ℕ) (hmK : ∀ j, Measurable (K j))
    (c : E→ℝ→ℝ) (hmC : ∀ j, Measurable (c j))
    (G : E→ℕ→(t : ℝ≥0)→(Iic t→ℝ×E)→ℝ) (hmG : ∀ j k t, Measurable (G j k t))
    (A : E→ℕ→ℝ≥0×U→ℝ) :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    (∀ j k t u, A j k (t,u) = limUnder atTop (fun n =>
        G j k (d n (C n t)) (fun s => V j (s.val,u)))) →
    Adapted (S.Fmap i) (fun t ω =>
      if t < S.hold 0 ω then O t ω else
        l ω + A (S.state 1 ω) (K (S.state 1 ω) (y ω)) (t-S.hold 0 ω,Ξ ω) + c (S.state 1 ω) (y ω)) := by
  dsimp only
  intro hA
  let F := S.Fmap i
  let T := S.hold 0
  let H (t : ℝ≥0) (ω : Ω) : ℝ×ℝ×E :=
    if T ω ≤ t then (l ω,y ω,S.state 1 ω) else (0,0,i)
  let D (j : E) (t : ℝ≥0) : Set Ω := {ω | T ω≤t ∧ S.state 1 ω = j}
  let K' (j : E) (t : ℝ≥0) (ω : Ω) := K j (H t ω).2.1
  let B (j : E) (t : ℝ≥0) (ω : Ω) :=
    if ω ∈ D j t then A j (K' j t ω) (t-T ω,Ξ ω) else 0
  let Z (t : ℝ≥0) (ω : Ω) := ∑ j : E,B j t ω
  have hT : IsStoppingTime F (fun ω => (T ω:WithTop ℝ≥0)) := by
    simpa [T,epoch] using Mata2024.Bridges.switchEpochStoppingTime S hS i 1
  have he (t : ℝ≥0) : MeasurableSet[F t] {ω | T ω ≤ t} := by
    simpa only [WithTop.coe_le_coe] using hT t
  have hD (j : E) (t : ℝ≥0) : MeasurableSet[F t] (D j t) := by
    have Hm : Measurable[F t] (fun ω => (H t ω).2.2) := measurable_snd.comp (measurable_snd.comp (hHead t))
    have h := (he t).inter ((hS.2.1 {j}).preimage Hm)
    exact h.congr (by ext ω; by_cases hf : T ω ≤ t <;> simp [H,D,hf])
  have hmK' (j : E) : Adapted F (K' j) :=
    fun t => (hmK j).comp (measurable_fst.comp (measurable_snd.comp (hHead t)))
  have hb (j : E) : Adapted F (B j) := by
    have Hs := Mata2024.Bridges.adaptedObservedSuffixPolicy S hS i j (V j) (hmV j) Ξ hmΞ
      (hShift j) hT (K' j) (hmK' j) (D j) (hD j)
      (ae_of_all _ (fun ω t h => h)) (G j) (hmG j)
    simpa only [B,hA,T] using Hs
  have hz : Adapted F Z := fun t => Finset.measurable_sum _ (fun j _ => hb j t)
  let δ (t : ℝ≥0) (ω : Ω) := ∑ j : E,if ω ∈ D j t then c j (H t ω).2.1 else 0
  have hd : Adapted F δ := fun t => Finset.measurable_sum _ (fun j _ => Measurable.ite (hD j t)
    ((hmC j).comp (measurable_fst.comp (measurable_snd.comp (hHead t)))) measurable_const)
  intro t
  have hm : Measurable[F t] (fun ω =>
      if ω ∈ {ω | T ω≤t}ᶜ then O t ω else (H t ω).1+Z t ω+δ t ω) :=
    Measurable.ite ((he t).compl) (hmO t) (((measurable_fst.comp (hHead t)).add (hz t)).add (hd t))
  convert hm using 1
  funext ω
  by_cases hh : T ω ≤ t
  · have hnot : ¬ t < T ω := not_lt_of_ge hh
    have hZ : Z t ω = A (S.state 1 ω) (K (S.state 1 ω) (y ω)) (t-T ω,Ξ ω) := by
      classical
      simp [Z,B,D,K',H,hh,eq_comm]
    have hδ : δ t ω = c (S.state 1 ω) (y ω) := by
      classical
      simp [δ,D,H,hh,eq_comm]
    simp [T] at hh hnot
    simp [T,H,hZ,hδ,hh,hnot]
  · have hh' : t < T ω := lt_of_not_ge hh
    simp [T] at hh hh'
    simp [T,hh,hh']
