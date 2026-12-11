-- Prove2me | solution 1 for Mata2024.Bridges.canonicalRawPositiveCash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:58:22.10549+00:00
-- url     : https://prove2.me/submissions/460f2e8c-919d-4e10-9729-373082f854bc

import Theorems.hex_8a.hex_42.Thm_Mata2024_Bridges_rawDyadicPathEvaluator
import Theorems.hex_ea.hex_3a.Thm_Mata2024_Bridges_canonicalRawRationalCash
import Theorems.hex_8f.hex_02.Thm_Mata2024_Bridges_positiveLegReflectionPath
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (b : ℝ) (hb : 0 < b) :
    ∃ L R : ℝ≥0×(ℝ≥0→ℝ) → ℝ, Measurable L ∧ Measurable R ∧
      ∀ (Y : ℝ≥0→ℝ), IsCadlag Y →
        ∀ t : ℝ≥0, L (t,Y) = Lst (fun s => if s < 0 then 0 else Y s.toNNReal) b (t:ℝ)
          ∧ R (t,Y) = Rst (fun s => if s < 0 then 0 else Y s.toNNReal) b (t:ℝ) := by
  obtain ⟨G,hmG,hG⟩ := Mata2024.Bridges.canonicalRawRationalCash b hb
  let d (k j : ℕ) : ℚ := (j:ℚ)/(2:ℚ)^k
  let f (k j : ℕ) (Y : ℝ≥0→ℝ) := G (d k j,Y)
  have hf (k j : ℕ) : Measurable (f k j) := hmG.comp (measurable_const.prodMk measurable_id)
  obtain ⟨L,hmL,hL⟩ := Mata2024.Bridges.rawDyadicPathEvaluator
    (fun k j Y => (f k j Y).1) (fun k j => measurable_fst.comp (hf k j))
  obtain ⟨R,hmR,hR⟩ := Mata2024.Bridges.rawDyadicPathEvaluator
    (fun k j Y => (f k j Y).2) (fun k j => measurable_snd.comp (hf k j))
  refine ⟨L,R,hmL,hmR,?_⟩
  intro Y hY t
  let y (s : ℝ) := if s < 0 then 0 else Y s.toNNReal
  let U (t : ℝ≥0) := Lst y b (t:ℝ)
  let V (t : ℝ≥0) := Rst y b (t:ℝ)
  have H := Mata2024.Bridges.positiveLegReflectionPath Y hY b 0 hb
  have E (k j : ℕ) : (d k j : ℝ) = (((j:ℝ≥0)/(2:ℝ≥0)^k):ℝ) := by
    simp [d]
  have hEq (k j : ℕ) : f k j Y = (U ((j:ℝ≥0)/(2:ℝ≥0)^k),V ((j:ℝ≥0)/(2:ℝ≥0)^k)) := by
    show G (d k j,Y) = _
    rw [hG _ Y hY,E]
    rfl
  exact ⟨hL Y U (fun k j => congrArg Prod.fst (hEq k j))
      (by simpa only [zero_add] using H.2.2.2.2.1) t,
    hR Y V (fun k j => congrArg Prod.snd (hEq k j))
      (by simpa only [zero_add] using H.2.2.2.2.2.1) t⟩
