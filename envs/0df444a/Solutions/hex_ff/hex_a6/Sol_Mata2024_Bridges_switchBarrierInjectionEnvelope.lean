-- Prove2me | solution 1 for Mata2024.Bridges.switchBarrierInjectionEnvelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:56:21.578473+00:00
-- url     : https://prove2.me/submissions/6338fd84-e954-462b-a8ba-7cd71a1fab47

import Theorems.hex_e2.hex_4a.Thm_Mata2024_Bridges_switchChooseRegimeBenchmark
import Theorems.hex_a0.hex_d7.Thm_Mata2024_Bridges_switchRegimeBenchmarkExpectedFinite
import Theorems.hex_7e.hex_fc.Thm_Mata2024_Bridges_switchEnvelopeIntegrability
import Theorems.hex_11.hex_a7.Thm_Mata2024_Bridges_switchBarrierMatchesCanonical
import Theorems.hex_14.hex_d5.Thm_Mata2024_Bridges_switchDriverBoundedVariation
import Theorems.hex_ab.hex_3b.Thm_Mata2024_Bridges_switchEpochBracket
import Theorems.hex_c9.hex_b3.Thm_Mata2024_Bridges_discountedPriorSegmentCharges
import Theorems.hex_72.hex_22.Thm_Mata2024_Bridges_finiteUnitEnvelope
import Theorems.hex_7b.hex_e1.Thm_Mata2024_Bridges_canonicalInjectionPrefixEnvelope
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S)
    (i : E) (x : ℝ) (b : E → ℝ) (hb : Barriers S b)
    (π : Policy Ω) (hp : IsSwitchBarrier S i b x π) (a : ℝ) (ha : 0 < a) :
    ∃ B : ℕ→Ω→ℝ≥0∞,
      (∫⁻ ω, ∑' n, ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ)))*B n ω ∂S.Pmap i) < ⊤ ∧
      ∀ᵐ ω ∂S.Pmap i, ∀ t : ℝ≥0, ENNReal.ofReal (π.R t ω) ≤
        ∑' n, if epoch S n ω ≤ t then B n ω else 0 := by
  let P := S.Pmap i
  let W (n : ℕ) (ω : Ω) := ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ)))
  let F := fun z : ℝ≥0 × (ℝ≥0 → ℝ) =>
    ∑ l ∈ Finset.range (⌊(z.1 : ℝ)⌋₊+1), ⨆ r : ℚ, ENNReal.ofReal
      (|z.2 ((l : ℝ≥0)+min 1 (Real.toNNReal (r : ℝ)))-z.2 l|)
  let D (n : ℕ) (ω : Ω) := F (S.hold n ω,S.driver (n,S.state n ω) ω)
  let C (n : ℕ) (ω : Ω) := D n ω+ENNReal.ofReal (|S.mark (n,S.state n ω,S.state (n+1) ω) ω|)
  obtain ⟨G,A,hG,hA,hMom,hDom⟩ := Mata2024.Bridges.switchChooseRegimeBenchmark S hS b hb
  let Q (n : ℕ) (ω : Ω) := G (S.state n ω) (S.hold n ω,S.driver (n,S.state n ω) ω)
  let K (n : ℕ) (ω : Ω) := Nat.casesOn (motive := fun _ => ℝ≥0∞) n (ENNReal.ofReal (max 0 (-x))) (fun j => 2*C j ω)
  let B (n : ℕ) (ω : Ω) := Q n ω+K n ω
  obtain ⟨hmC,hC⟩ := Mata2024.Bridges.switchEnvelopeIntegrability S hS i a ha
  obtain ⟨hmQ,hQ⟩ := Mata2024.Bridges.switchRegimeBenchmarkExpectedFinite S hS.1 i a ha G hG A hA hMom
  have hmC' (n : ℕ) : Measurable (C n) := hmC n
  have hmQ' (n : ℕ) : Measurable (Q n) := hmQ n
  have hC' : (∫⁻ ω,∑' n,W n ω*C n ω ∂P) < ⊤ := hC
  have hQ' : (∫⁻ ω,∑' n,W n ω*Q n ω ∂P) < ⊤ := hQ
  have hmW (n : ℕ) : Measurable (W n) := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp
      ((measurable_coe_nnreal_real.comp (Finset.measurable_sum _ fun l _ =>
        (hS.1.2.2.2.1 l).2)).const_mul _))
  have hmWC : Measurable (fun ω => ∑' n,W n ω*C n ω) :=
    Measurable.tsum (fun n => (hmW n).mul (hmC' n))
  have hmWQ : Measurable (fun ω => ∑' n,W n ω*Q n ω) :=
    Measurable.tsum (fun n => (hmW n).mul (hmQ' n))
  have hW₀ (ω : Ω) : W 0 ω ≤ 1 := by simp [W,epoch]
  have hWpos (n : ℕ) (ω : Ω) : 0 < W n ω := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hW (n : ℕ) (ω : Ω) : W (n+1) ω ≤ W n ω := by
    have H : epoch S n ω ≤ epoch S (n+1) ω := by
      unfold epoch
      rw [Finset.sum_range_succ]
      exact le_self_add
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (by exact_mod_cast H) (neg_nonpos.mpr ha.le)))
  refine ⟨B,?_,?_⟩
  · have H (ω : Ω) : (∑' n,W n ω*B n ω) ≤
        (∑' n,W n ω*Q n ω)+ENNReal.ofReal (max 0 (-x))+2*(∑' n,W n ω*C n ω) :=
      Mata2024.Bridges.discountedPriorSegmentCharges (fun n => W n ω) (fun n => C n ω)
        (fun n => Q n ω) (ENNReal.ofReal (max 0 (-x))) 2 (hW₀ ω) (fun n => hW n ω)
    apply lt_of_le_of_lt (lintegral_mono H)
    have hmPlus : Measurable (fun ω => (∑' n,W n ω*Q n ω)+ENNReal.ofReal (max 0 (-x))) :=
      hmWQ.add measurable_const
    have hmConst : Measurable (fun _ : Ω => ENNReal.ofReal (max 0 (-x))) := measurable_const
    rw [lintegral_add_left hmPlus,lintegral_add_right _ hmConst,
      lintegral_const,lintegral_const_mul 2 hmWC]
    letI : IsProbabilityMeasure P := (hS.1.2.2.1 i).2.1
    rw [measure_univ,mul_one]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hQ',ENNReal.ofReal_lt_top⟩,
      ENNReal.mul_lt_top (by norm_num) hC'⟩
  have H := hS.1
  obtain ⟨_,_,_,_,_,_,hpRaw,_,hCad,_,_,_,_⟩ := H
  have hVar :
      ∀ᵐ ω ∂S.Pmap i, ∀ n j, BV (S.single j) → LocallyBoundedVariationOn (S.driver (n,j) ω) univ := by
    refine ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun j => ?_))
    by_cases h : BV (S.single j)
    · exact (Mata2024.Bridges.switchDriverBoundedVariation S hS.1 i j n h).mono (fun _ hw _ => hw)
    · exact ae_of_all _ (fun _ hw => (h hw).elim)
  filter_upwards [hVar,hCad i,hpRaw i,ae_lt_top hmWC hC'.ne,
    Mata2024.Bridges.switchEpochBracket S hS.1 i,
    Mata2024.Bridges.switchBarrierMatchesCanonical S hS.1 i x b hb π hp]
    with ω hVar hCad hRaw hFin hE hForm
  let ep (n : ℕ) := epoch S n ω
  let s (n : ℕ) := S.state n ω
  let Y (n : ℕ) := S.driver (n,s n) ω
  let h (n : ℕ) := S.hold n ω
  let m (n : ℕ) := S.mark (n,s n,s (n+1)) ω
  let c (n : ℕ) := b (s n)
  have hy0 (n : ℕ) : Y n 0 = 0 := (hCad n (s n)).1
  have hy (n : ℕ) : IsCadlag (Y n) := (hCad n (s n)).2
  have hv (n : ℕ) : c n = 0 → LocallyBoundedVariationOn (Y n) univ := by
    intro hz
    rcases hb (s n) with hh | ⟨_,hBV⟩
    · exact (hh.ne' hz).elim
    · exact hVar n (s n) hBV
  have ha₀ (n : ℕ) : 0 < c n ∨ c n = 0 ∧ LocallyBoundedVariationOn (Y n) univ := by
    rcases hb (s n) with hh | ⟨hz,_⟩
    · exact Or.inl hh
    · exact Or.inr ⟨hz,hv n hz⟩
  have hh (n : ℕ) : 0 < h n := (hRaw.2.1 n).1
  have hDf (n : ℕ) : D n ω < ⊤ := by
    have H : W n ω*C n ω ≤ ∑' j,W j ω*C j ω := ENNReal.le_tsum n
    have hc : C n ω < ⊤ := by
      by_contra! h
      rw [top_le_iff.mp h,ENNReal.mul_top (hWpos n ω).ne'] at H
      exact hFin.not_ge H
    exact le_self_add.trans_lt hc
  have hAbs (n : ℕ) (u : ℝ≥0) (hu : u ≤ h n) :
      ENNReal.ofReal (|Y n u|) ≤ D n ω :=
    Mata2024.Bridges.finiteUnitEnvelope (Y n) (hy0 n) (fun s => (hy n s).1) (h n) u hu
  have hBench (n : ℕ) : ENNReal.ofReal (if 0 < c n then
        Rst (fun t => if t < 0 then 0 else Y n t.toNNReal) (c n) (h n : ℝ)
      else (variationOnFromTo (Y n) univ 0 (h n)-Y n (h n))/2) ≤ Q n ω :=
    hDom (s n) (h n) (Y n) (hy n) (hy0 n) (hv n)
  intro t
  let N := segmentIndex S t ω
  have hIdx := (hE.2.2.2.2 t N).mp rfl
  have hT : t-ep N ≤ h N := by
    have hsucc : ep (N+1) = ep N+h N := Finset.sum_range_succ _ _
    exact tsub_le_iff_right.mpr (by rw [add_comm,← hsucc]; exact hIdx.2.le)
  have H := Mata2024.Bridges.canonicalInjectionPrefixEnvelope Y hy0 hy c m x h hh ha₀
    (fun n => D n ω) (fun n => Q n ω) hDf hAbs hBench N (t-ep N) hT
  have hr := (hForm t).2
  have hd (j : ℕ) : ((epoch S (j+1) ω : ℝ)-(epoch S j ω : ℝ)) = (h j : ℝ) := by
    have he : epoch S (j+1) ω = epoch S j ω+S.hold j ω := Finset.sum_range_succ _ _
    rw [he,NNReal.coe_add,add_comm,add_sub_cancel_right]
  have hAge : ((t:ℝ)-(epoch S N ω : ℝ)).toNNReal = t-ep N := by
    rw [← NNReal.coe_inj,Real.coe_toNNReal _ (sub_nonneg.mpr (by exact_mod_cast hIdx.1)),
      NNReal.coe_sub hIdx.1]
  dsimp only at hr
  dsimp only [N,ep] at hAge
  simp_rw [hd,Real.toNNReal_coe] at hr
  rw [hAge] at hr
  rw [hr]
  have H' := H
  simp_rw [Real.toNNReal_coe] at H'
  apply H'.trans
  let f (n : ℕ) := if ep n ≤ t then B n ω else 0
  apply le_trans (b := ∑ j ∈ Finset.range (N+1),f j) _ (ENNReal.sum_le_tsum _)
  · apply le_of_eq (Finset.sum_congr rfl ?_)
    intro j hj
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hcap : ep j ≤ t := (hE.1.monotone hj').trans hIdx.1
    simp [f,B,K,C,hcap,m,s]
