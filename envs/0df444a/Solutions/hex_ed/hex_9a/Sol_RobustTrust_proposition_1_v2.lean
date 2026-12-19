-- Prove2me | solution 1 for RobustTrust.proposition_1_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:11:21.857008+00:00
-- url     : https://prove2.me/submissions/c121f620-15ca-4e0d-82ba-9abbbae364cb

import Mathlib
import Definitions.hex_f9.hex_01.Def_RobustTrust_Binary_v2
import Theorems.hex_2f.hex_dc.Thm_RobustTrust_tre_equivalence
import Theorems.hex_83.hex_3b.Thm_RobustTrust_binary_psi_solution_exists
import Theorems.hex_29.hex_a1.Thm_RobustTrust_psi_solution_unique_in_D
import Theorems.hex_f4.hex_4b.Thm_RobustTrust_binary_tre_exists
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust
namespace P1V2

lemma cut_strict {V : ℝ → ℝ} {lo hi : ℝ} (hVc : ContinuousOn V (Icc lo hi))
    (hVp : ∀ x ∈ Ioo lo hi, 0 < V x) (hlt : lo < hi) :
    lo < cutoffB V lo hi ∧ cutoffB V lo hi < hi := by
  have hVi : IntervalIntegrable V volume lo hi := hVc.intervalIntegrable_of_Icc hlt.le
  have hxVi : IntervalIntegrable (fun x => x * V x) volume lo hi :=
    (continuousOn_id.mul hVc).intervalIntegrable_of_Icc hlt.le
  have hpos : 0 < ∫ x in lo..hi, V x := intervalIntegral.intervalIntegral_pos_of_pos_on hVi hVp hlt
  have h1 : 0 < ∫ x in lo..hi, (x - lo) * V x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (((continuousOn_id.sub continuousOn_const).mul hVc).intervalIntegrable_of_Icc hlt.le)
      (fun x hx => mul_pos (by linarith [hx.1]) (hVp x hx)) hlt
  have h2 : 0 < ∫ x in lo..hi, (hi - x) * V x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (((continuousOn_const.sub continuousOn_id).mul hVc).intervalIntegrable_of_Icc hlt.le)
      (fun x hx => mul_pos (by linarith [hx.2]) (hVp x hx)) hlt
  have e1 : ∫ x in lo..hi, (x - lo) * V x = (∫ x in lo..hi, x * V x) - lo * ∫ x in lo..hi, V x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hxVi (hVi.const_mul lo)]
    congr 1; funext x; ring
  have e2 : ∫ x in lo..hi, (hi - x) * V x = hi * (∫ x in lo..hi, V x) - ∫ x in lo..hi, x * V x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hVi.const_mul hi) hxVi]
    congr 1; funext x; ring
  unfold cutoffB; rw [if_pos hlt]
  constructor
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_iff₀ hpos]; linarith

lemma bcut {V : ℝ → ℝ} (hVc : ContinuousOn V (Icc 0 1)) (hVp : ∀ x ∈ Ioo (0:ℝ) 1, 0 < V x)
    {μ0 : ℝ} (hμ0 : 0 < μ0) (hμ1 : μ0 < 1) {l h : ℝ} (hr : (l, h) ∈ rectD μ0) :
    0 < cutoffB V l h ∧ cutoffB V l h < 1 := by
  obtain ⟨⟨hl0, hlμ⟩, ⟨hμh, hh1⟩⟩ : l ∈ Icc (0:ℝ) μ0 ∧ h ∈ Icc μ0 1 := hr
  rcases (hlμ.trans hμh).lt_or_eq with hlt | heq
  · have := cut_strict (hVc.mono (Icc_subset_Icc hl0 hh1))
      (fun x hx => hVp x ⟨hl0.trans_lt hx.1, hx.2.trans_le hh1⟩) hlt
    exact ⟨hl0.trans_lt this.1, this.2.trans_le hh1⟩
  · have hlv : l = μ0 := le_antisymm hlμ (hμh.trans heq.symm.le)
    have : cutoffB V l h = l := by unfold cutoffB; rw [if_neg (by rw [heq]; exact lt_irrefl _)]
    rw [this, hlv]; exact ⟨hμ0, hμ1⟩

section dens
variable {dens : ℝ → ℝ} (hd : ContinuousOn dens (Icc 0 1)) (hdp : ∀ x ∈ Icc (0:ℝ) 1, 0 < dens x)
include hd

lemma isub {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (c : ℝ) :
    ∫ x in u..v, (x - c) * dens x = (∫ x in u..v, x * dens x) - c * ∫ x in u..v, dens x := by
  have h1 : IntervalIntegrable (fun x => x * dens x) volume u v :=
    ((continuousOn_id.mul hd).mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have h2 : IntervalIntegrable dens volume u v := (hd.mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h1 (h2.const_mul c)]
  congr 1; funext x; ring

include hdp

lemma ipos {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u < v) :
    0 < ∫ x in u..v, dens x :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((hd.mono (uIcc_subset_Icc hu hv)).intervalIntegrable)
    (fun x hx => hdp x ⟨hu.1.trans hx.1.le, hx.2.le.trans hv.2⟩) huv

lemma inn {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u ≤ v) :
    0 ≤ ∫ x in u..v, dens x :=
  intervalIntegral.integral_nonneg huv
    (fun x hx => (hdp x ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩).le)

lemma eq8_iff {V : ℝ → ℝ} {α l h : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hl : l ∈ Icc (0:ℝ) 1)
    (hb : 0 < cutoffB V l h ∧ cutoffB V l h < 1) :
    eq8_v2 V dens α l h ↔ psi1_v2 V dens α l h = 0 := by
  set b := cutoffB V l h
  have hb1 : b ∈ Icc (0:ℝ) 1 := ⟨hb.1.le, hb.2.le⟩
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hden : 0 < α * (∫ x in (0:ℝ)..l, dens x) + (1 - α) * (∫ x in b..1, dens x) := by
    have := mul_nonneg hα0 (inn hd hdp m0 hl hl.1)
    have := mul_pos (by linarith : (0:ℝ) < 1 - α) (ipos hd hdp hb1 m1 hb.2)
    linarith
  have hpsi : psi1_v2 V dens α l h =
      (α * (∫ x in (0:ℝ)..l, x * dens x) + (1 - α) * (∫ x in b..1, x * dens x)) -
        l * (α * (∫ x in (0:ℝ)..l, dens x) + (1 - α) * (∫ x in b..1, dens x)) := by
    unfold psi1_v2; rw [isub hd m0 hl, isub hd hb1 m1]; ring
  unfold eq8_v2
  constructor
  · rintro ⟨-, hq⟩
    rw [div_eq_iff hden.ne'] at hq
    rw [hpsi]; linarith
  · intro hz
    refine ⟨hden.ne', ?_⟩
    rw [div_eq_iff hden.ne']; rw [hpsi] at hz; linarith

lemma eq9_iff {V : ℝ → ℝ} {α l h : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hh : h ∈ Icc (0:ℝ) 1)
    (hb : 0 < cutoffB V l h ∧ cutoffB V l h < 1) :
    eq9_v2 V dens α l h ↔ psi2_v2 V dens α l h = 0 := by
  set b := cutoffB V l h
  have hb1 : b ∈ Icc (0:ℝ) 1 := ⟨hb.1.le, hb.2.le⟩
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hden : 0 < α * (∫ x in h..1, dens x) + (1 - α) * (∫ x in (0:ℝ)..b, dens x) := by
    have := mul_nonneg hα0 (inn hd hdp hh m1 hh.2)
    have := mul_pos (by linarith : (0:ℝ) < 1 - α) (ipos hd hdp m0 hb1 hb.1)
    linarith
  have hpsi : psi2_v2 V dens α l h =
      (α * (∫ x in h..1, x * dens x) + (1 - α) * (∫ x in (0:ℝ)..b, x * dens x)) -
        h * (α * (∫ x in h..1, dens x) + (1 - α) * (∫ x in (0:ℝ)..b, dens x)) := by
    unfold psi2_v2; rw [isub hd hh m1, isub hd m0 hb1]; ring
  unfold eq9_v2
  constructor
  · rintro ⟨-, hq⟩
    rw [div_eq_iff hden.ne'] at hq
    rw [hpsi]; linarith
  · intro hz
    refine ⟨hden.ne', ?_⟩
    rw [div_eq_iff hden.ne']; rw [hpsi] at hz; linarith

end dens

end P1V2
end RobustTrust

open RobustTrust RobustTrust.P1V2 in
theorem solution (D : DecisionProblem (Fin 2)) (τ : Measure (Belief (Fin 2))) (dens : ℝ → ℝ)
    (hS : IsBinarySetting D τ dens) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) :
    ∃ lo hi : ℝ,
      (α ≤ 1 / 2 → lo = binPrior dens ∧ hi = binPrior dens) ∧
      (1 / 2 < α → α < 1 →
        {p : ℝ × ℝ | p ∈ rectD (binPrior dens) ∧ eq8_v2 (secondDeriv (binU D)) dens α p.1 p.2 ∧
          eq9_v2 (secondDeriv (binU D)) dens α p.1 p.2} = {(lo, hi)}) ∧
      (α = 1 → lo = 0 ∧ hi = 1) ∧
      (∃ σ : AgentStrat D, IsOptimal D τ α σ) ∧
      ∀ σ : AgentStrat D, IsOptimal D τ α σ →
        ∃ (σ' : AgentStrat D) (P : Belief (Fin 2) → Belief (Fin 2)),
          IsTRS D σ' (trustInterval lo hi) P ∧ IsRR D τ α σ' ∧ Equivalent D τ α σ σ' := by
  have hS' := hS
  obtain ⟨hD, hd, hdp, hd1, -, hreg, hC2, hpos⟩ := hS
  set V := secondDeriv (binU D) with hVdef
  have hU'cd : ContDiffOn ℝ 1 (derivWithin (binU D) (Icc 0 1)) (Icc 0 1) :=
    hC2.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
  have hVc : ContinuousOn V (Icc 0 1) :=
    (hU'cd.derivWithin (m := 0) (uniqueDiffOn_Icc zero_lt_one) (by norm_num)).continuousOn
  have hVi : IntervalIntegrable V volume 0 1 := hVc.intervalIntegrable_of_Icc zero_le_one
  have hdI : ∀ x ∈ Ioo (0:ℝ) 1, 0 < dens x := fun x hx => hdp x (Ioo_subset_Icc_self hx)
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hdi : IntervalIntegrable dens volume 0 1 := hd.intervalIntegrable_of_Icc zero_le_one
  have hxdi : IntervalIntegrable (fun x => x * dens x) volume 0 1 :=
    (continuousOn_id.mul hd).intervalIntegrable_of_Icc zero_le_one
  have hμpos : 0 < binPrior dens :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hxdi (fun x hx => mul_pos hx.1 (hdI x hx))
      zero_lt_one
  have hμlt : binPrior dens < 1 := by
    have e : ∫ x in (0:ℝ)..1, (1 - x) * dens x = 1 - binPrior dens := by
      rw [show (fun x : ℝ => (1 - x) * dens x) = fun x => dens x - x * dens x from by
        funext x; ring, intervalIntegral.integral_sub hdi hxdi, hd1]; rfl
    have : 0 < ∫ x in (0:ℝ)..1, (1 - x) * dens x :=
      intervalIntegral.intervalIntegral_pos_of_pos_on
        (((continuousOn_const.sub continuousOn_id).mul hd).intervalIntegrable_of_Icc zero_le_one)
        (fun x hx => mul_pos (by linarith [hx.2]) (hdI x hx)) zero_lt_one
    linarith
  have pack : ∀ lo hi : ℝ, ((α ≤ 1 / 2 ∧ lo = binPrior dens ∧ hi = binPrior dens) ∨
      (1 / 2 < α ∧ α < 1 ∧ psi1_v2 V dens α lo hi = 0 ∧
        psi2_v2 V dens α lo hi = 0 ∧ 0 < lo ∧ lo < hi ∧ hi < 1) ∨
      (α = 1 ∧ lo = 0 ∧ hi = 1)) →
      (∃ σ : AgentStrat D, IsOptimal D τ α σ) ∧
      ∀ σ : AgentStrat D, IsOptimal D τ α σ →
        ∃ (σ' : AgentStrat D) (P : Belief (Fin 2) → Belief (Fin 2)),
          IsTRS D σ' (trustInterval lo hi) P ∧ IsRR D τ α σ' ∧ Equivalent D τ α σ σ' := by
    intro lo hi hc
    obtain ⟨hinfo, σs, βs, p, P, hβM, hadv, hp, hbo, htrs⟩ :=
      binary_tre_exists D τ dens hS' α hα lo hi hc
    have key := tre_equivalence D hD hreg (binBelief (binPrior dens)) τ hinfo α hα σs βs p
      (trustInterval lo hi) P hβM hadv hp hbo htrs
    exact ⟨⟨σs, key.1⟩, fun σ hσ => by
      obtain ⟨σ', h1, h2, h3⟩ := key.2 σ hσ
      exact ⟨σ', P, h1, h2, h3⟩⟩
  rcases le_or_gt α (1 / 2) with hαh | hαh
  · exact ⟨binPrior dens, binPrior dens, fun _ => ⟨rfl, rfl⟩,
      fun h _ => absurd h (not_lt.2 hαh), fun h => by linarith,
      pack _ _ (Or.inl ⟨hαh, rfl, rfl⟩)⟩
  rcases hα.2.lt_or_eq with hα1 | hα1
  · obtain ⟨lo, hi, hrect, hp1, hp2, hlo, hlh, hhi⟩ :=
      binary_psi_solution_exists dens V hd hdp hd1 hVi hpos α ⟨hαh, hα1⟩
    refine ⟨lo, hi, fun h => by linarith, fun _ _ => ?_, fun h => by linarith,
      pack lo hi (Or.inr (Or.inl ⟨hαh, hα1, hp1, hp2, hlo, hlh, hhi⟩))⟩
    have hα0 : 0 ≤ α := hα.1
    ext ⟨l, h⟩
    simp only [mem_setOf_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hr, h8, h9⟩
      have hb := bcut hVc hpos hμpos hμlt hr
      have hl1 : l ∈ Icc (0:ℝ) 1 := ⟨hr.1.1, hr.1.2.trans hμlt.le⟩
      have hh1 : h ∈ Icc (0:ℝ) 1 := ⟨hμpos.le.trans hr.2.1, hr.2.2⟩
      have q1 := (eq8_iff hd hdp hα0 hα1 hl1 hb).1 h8
      have q2 := (eq9_iff hd hdp hα0 hα1 hh1 hb).1 h9
      exact psi_solution_unique_in_D dens V hd hdp hVi hpos α (binPrior dens) hαh.le hα1 (l, h)
        (lo, hi) hr hrect q1 q2 hp1 hp2
    · intro heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ heq
      have hb := bcut hVc hpos hμpos hμlt hrect
      exact ⟨hrect, (eq8_iff hd hdp hα0 hα1 ⟨hlo.le, (hlh.trans hhi).le⟩ hb).2 hp1,
        (eq9_iff hd hdp hα0 hα1 ⟨(hlo.trans hlh).le, hhi.le⟩ hb).2 hp2⟩
  · subst hα1
    exact ⟨0, 1, fun h => by norm_num at h, fun _ h2 => absurd h2 (lt_irrefl _),
      fun _ => ⟨rfl, rfl⟩, pack 0 1 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
