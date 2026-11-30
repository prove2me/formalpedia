-- Prove2me | solution 1 for FeinbergLiang.ACOE.average_sS_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:28:13.963605+00:00
-- url     : https://prove2.me/submissions/e044e5b3-c44c-425f-9dbd-78be981b45d8

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
import Theorems.hex_e3.hex_e7.Thm_FeinbergLiang_ACOE_inventory_relvalue_subseq
import Theorems.hex_2a.hex_7f.Thm_FeinbergLiang_ACOE_inventory_acoe_limit_policy
import Theorems.hex_ea.hex_b7.Thm_FeinbergLiang_ACOE_avgCost_stationary_le_of_super
import Theorems.hex_4e.hex_40.Thm_FeinbergLiang_ACOE_limsup_vDisc_le_avgCost
import Theorems.hex_ec.hex_5a.Thm_FeinbergLiang_ACOE_inventory_uniform_bounds
import Theorems.hex_04.hex_37.Thm_FeinbergLiang_ACOE_inventory_wLower_tendsto
import Theorems.hex_d1.hex_20.Thm_FeinbergLiang_ACOE_inventory_basic
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal
open FeinbergLiang.ACOE

namespace FLA_MAIN_T44

lemma uTilde_le_sub (D : InventoryData) (β : ℕ → ℝ) (χ : ℕ → ℕ) (hχ : StrictMono χ) (x : ℝ) :
    uTilde (inventoryMDP D) β x ≤ uTilde (inventoryMDP D) (β ∘ χ) x := by
  unfold uTilde
  have ht : Tendsto (Prod.map χ id) (atTop ×ˢ 𝓝 x) (atTop ×ˢ 𝓝 x) :=
    hχ.tendsto_atTop.prodMap tendsto_id
  have := liminf_le_liminf_of_le ht (u := fun p : ℕ × ℝ => uRel (inventoryMDP D) (β p.1) p.2)
  simpa [Filter.liminf, Filter.map_map, Function.comp_def] using this

lemma isDiscountSeq_comp {α : ℕ → ℝ} (hα : IsDiscountSeq α) {χ : ℕ → ℕ} (hχ : StrictMono χ) :
    IsDiscountSeq (α ∘ χ) :=
  ⟨fun _ => hα.1 _, hα.2.1.comp hχ.monotone, hα.2.2.comp hχ.tendsto_atTop⟩

lemma star_lt {D : InventoryData} {α : ℕ → ℝ} (hα : IsDiscountSeq α)
    (hα0 : alphaStar D < (α 0 : EReal)) (n : ℕ) : alphaStar D < (α n : EReal) :=
  lt_of_lt_of_le hα0 (EReal.coe_le_coe_iff.2 (hα.2.1 (Nat.zero_le n)))

lemma acoe_sub (D : InventoryData) (s' S' : ℝ → ℝ)
    (hopt : ∀ β ∈ Set.Ico (0 : ℝ) 1, alphaStar D < (β : EReal) →
      s' β ≤ S' β ∧ IsDiscOptimal (inventoryMDP D)
        (Policy.ofStationary (sSPolicy (s' β) (S' β)) (measurable_sSPolicy _ _)) β)
    (β : ℕ → ℝ) (hβ : IsDiscountSeq β) (hβ0 : alphaStar D < (β 0 : EReal)) (sS : ℝ × ℝ)
    (hsS : Tendsto (fun k => (s' (β k), S' (β k))) atTop (𝓝 sS)) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧
      (∀ x, uTilde (inventoryMDP D) (β ∘ χ) x ≠ ⊤) ∧
      (∀ x, Tendsto (fun k => uRel (inventoryMDP D) (β (χ k)) x) atTop
        (𝓝 (uTilde (inventoryMDP D) (β ∘ χ) x))) ∧
      (∀ C : Set ℝ, IsCompact C →
        TendstoUniformlyOn (fun k x => (uRel (inventoryMDP D) (β (χ k)) x).toReal)
          (fun x => (uTilde (inventoryMDP D) (β ∘ χ) x).toReal) atTop C) ∧
      Continuous (fun x => (uTilde (inventoryMDP D) (β ∘ χ) x).toReal) ∧
      sS.1 ≤ sS.2 ∧
      ∀ x, wLower (inventoryMDP D) + uTilde (inventoryMDP D) (β ∘ χ) x =
        (inventoryMDP D).cost x (sSPolicy sS.1 sS.2 x) +
          ∫⁻ y, uTilde (inventoryMDP D) (β ∘ χ) y ∂((inventoryMDP D).q (x, sSPolicy sS.1 sS.2 x)) := by
  obtain ⟨χ, hχ, ℓ, hℓ, hℓt, hfin, hpt, hunif, hcont, -⟩ := inventory_relvalue_subseq D β hβ hβ0
  obtain ⟨-, hwt⟩ := inventory_wLower_tendsto D β hβ hβ0
  have hℓw : ℓ = wLower (inventoryMDP D) := tendsto_nhds_unique hℓt (hwt.comp hχ.tendsto_atTop)
  subst hℓw
  obtain ⟨-, hfam⟩ := inventory_acoe_limit_policy D β hβ hβ0 χ hχ _ hℓ hℓt _ hfin hcont hunif
  obtain ⟨-, hlim⟩ := hfam s' S' hopt
  obtain ⟨h1, h2⟩ := hlim id strictMono_id sS (hsS.comp hχ.tendsto_atTop)
  exact ⟨χ, hχ, hfin, hpt, hunif, hcont, h1, h2⟩

end FLA_MAIN_T44

open FLA_MAIN_T44

theorem solution (D : InventoryData) (s' S' : ℝ → ℝ)
    (hopt : ∀ β ∈ Set.Ico (0 : ℝ) 1, alphaStar D < (β : EReal) →
      s' β ≤ S' β ∧ IsDiscOptimal (inventoryMDP D)
        (Policy.ofStationary (sSPolicy (s' β) (S' β)) (measurable_sSPolicy _ _)) β)
    (α : ℕ → ℝ) (hα : IsDiscountSeq α) (hα0 : alphaStar D < (α 0 : EReal)) :
    Bornology.IsBounded (Set.range fun n => (s' (α n), S' (α n))) ∧
    ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ sS : ℝ × ℝ,
      Tendsto (fun k => (s' (α (ψ k)), S' (α (ψ k)))) atTop (𝓝 sS) →
      sS.1 ≤ sS.2 ∧ IsAvgOptimal (inventoryMDP D) (Policy.ofStationary (sSPolicy sS.1 sS.2) (measurable_sSPolicy _ _)) ∧
      wLower (inventoryMDP D) ≠ ⊤ ∧ (∀ x, uTilde (inventoryMDP D) (α ∘ ψ) x ≠ ⊤) ∧
      ∀ x, (inventoryMDP D).cost x (sSPolicy sS.1 sS.2 x) + ∫⁻ y, uTilde (inventoryMDP D) (α ∘ ψ) y ∂((inventoryMDP D).q (x, sSPolicy sS.1 sS.2 x)) ≤
        wLower (inventoryMDP D) + uTilde (inventoryMDP D) (α ∘ ψ) x := by
  have hα0I : α 0 ∈ Set.Ico (0 : ℝ) 1 := hα.1 0
  obtain ⟨b, U, -, -, -, -, hUf, -, -, -, hU, -, hthr⟩ := inventory_uniform_bounds D (α 0) hα0I hα0
  have hIco : ∀ n, α n ∈ Set.Ico (α 0) 1 := fun n => ⟨hα.2.1 (Nat.zero_le n), (hα.1 n).2⟩
  refine ⟨?_, ?_⟩
  · refine ((Metric.isBounded_Icc (-b) b).prod (Metric.isBounded_Icc (-b) b)).subset ?_
    rintro _ ⟨n, rfl⟩
    obtain ⟨hle, hop⟩ := hopt (α n) (hα.1 n) (star_lt hα hα0 n)
    obtain ⟨h1, h2⟩ := hthr (α n) (hIco n) _ _ hle hop
    exact ⟨⟨h1, hle.trans h2⟩, ⟨h1.trans hle, h2⟩⟩
  intro ψ hψ sS hsS
  obtain ⟨hcm, -⟩ := inventory_basic D
  set β : ℕ → ℝ := α ∘ ψ with hβdef
  have hβ : IsDiscountSeq β := isDiscountSeq_comp hα hψ
  have hβ0 : alphaStar D < (β 0 : EReal) := star_lt hα hα0 (ψ 0)
  have hw : wLower (inventoryMDP D) ≠ ⊤ := (inventory_wLower_tendsto D α hα hα0).1
  obtain ⟨χ, hχ, hfin, -, -, hcont, hle, hACOE⟩ := acoe_sub D s' S' hopt β hβ hβ0 sS hsS
  have hfin1 : ∀ x, uTilde (inventoryMDP D) β x ≠ ⊤ :=
    fun x => ne_top_of_le_ne_top (hfin x) (uTilde_le_sub D β χ hχ x)
  set ũ := uTilde (inventoryMDP D) (β ∘ χ)
  have hũm : Measurable ũ := by
    have : ũ = fun x => ENNReal.ofReal (ũ x).toReal :=
      funext fun x => (ENNReal.ofReal_toReal (hfin x)).symm
    rw [this]; exact ENNReal.measurable_ofReal.comp hcont.measurable
  have hϕ := measurable_sSPolicy sS.1 sS.2
  refine ⟨hle, ?_, hw, hfin1, ?_⟩
  · intro x
    have h3 := avgCost_stationary_le_of_super (inventoryMDP D) hcm (sSPolicy sS.1 sS.2) hϕ ũ hũm _
      (fun x => (hACOE x).symm.le) x (hfin x)
    have h5 : ∀ π, wLower (inventoryMDP D) ≤ avgCost (inventoryMDP D) π x :=
      fun π => (limsup_vDisc_le_avgCost (inventoryMDP D) hcm π x).2
    exact le_antisymm (h3.trans (le_iInf h5)) (iInf_le _ _)
  · intro x
    obtain ⟨p, hpu, hp⟩ := exists_seq_tendsto_liminf
      (f := atTop ×ˢ 𝓝 x) (u := fun p : ℕ × ℝ => uRel (inventoryMDP D) (β p.1) p.2)
    have hp1 : Tendsto (fun j => (p j).1) atTop atTop := (tendsto_fst.comp hp)
    have hp2 : Tendsto (fun j => (p j).2) atTop (𝓝 x) := (tendsto_snd.comp hp)
    obtain ⟨κ, hκ, hκm⟩ := strictMono_subseq_of_tendsto_atTop hp1
    set k : ℕ → ℕ := fun j => (p (κ j)).1 with hkdef
    have hk : StrictMono k := hκm
    have hβk : IsDiscountSeq (β ∘ k) := isDiscountSeq_comp hβ hk
    have hβk0 : alphaStar D < ((β ∘ k) 0 : EReal) := star_lt hα hα0 (ψ (k 0))
    obtain ⟨χ', hχ', hfin', -, hunif', hcont', -, hACOE'⟩ :=
      acoe_sub D s' S' hopt (β ∘ k) hβk hβk0 sS (hsS.comp hk.tendsto_atTop)
    set ũ' := uTilde (inventoryMDP D) (β ∘ k ∘ χ')
    have hũ' : ũ' = uTilde (inventoryMDP D) ((β ∘ k) ∘ χ') := rfl
    set y : ℕ → ℝ := fun j => (p (κ (χ' j))).2 with hydef
    have hy : Tendsto y atTop (𝓝 x) := hp2.comp (hκ.comp hχ').tendsto_atTop
    have hC := hunif' (Metric.closedBall x 1) (isCompact_closedBall x 1)
    have hyC : Tendsto y atTop (𝓝[Metric.closedBall x 1] x) :=
      tendsto_nhdsWithin_iff.2 ⟨hy, hy.eventually (Metric.closedBall_mem_nhds x one_pos)⟩
    have hreal := hC.tendsto_comp hcont'.continuousAt.continuousWithinAt hyC
    have hfinj : ∀ j, uRel (inventoryMDP D) (β (k (χ' j))) (y j) ≠ ⊤ := fun j =>
      ne_top_of_le_ne_top (hUf _) (hU _ (hIco _) _)
    have hT1 : Tendsto (fun j => uRel (inventoryMDP D) (β (k (χ' j))) (y j)) atTop
        (𝓝 (uTilde (inventoryMDP D) ((β ∘ k) ∘ χ') x)) := by
      have := (ENNReal.continuous_ofReal.tendsto _).comp hreal
      rw [Function.comp_def] at this
      simp only [ENNReal.ofReal_toReal (hfin' x)] at this
      refine this.congr fun j => ?_
      exact ENNReal.ofReal_toReal (hfinj j)
    have hT2 : Tendsto (fun j => uRel (inventoryMDP D) (β (k (χ' j))) (y j)) atTop
        (𝓝 (uTilde (inventoryMDP D) β x)) :=
      hpu.comp (hκ.comp hχ').tendsto_atTop
    have heq : uTilde (inventoryMDP D) ((β ∘ k) ∘ χ') x = uTilde (inventoryMDP D) β x :=
      tendsto_nhds_unique hT1 hT2
    have hle1 : ∀ z, uTilde (inventoryMDP D) β z ≤ uTilde (inventoryMDP D) ((β ∘ k) ∘ χ') z :=
      fun z => by
        have := uTilde_le_sub D β (k ∘ χ') (hk.comp hχ') z
        simpa [Function.comp_def] using this
    calc (inventoryMDP D).cost x (sSPolicy sS.1 sS.2 x) +
          ∫⁻ z, uTilde (inventoryMDP D) β z ∂((inventoryMDP D).q (x, sSPolicy sS.1 sS.2 x))
        ≤ (inventoryMDP D).cost x (sSPolicy sS.1 sS.2 x) +
          ∫⁻ z, uTilde (inventoryMDP D) ((β ∘ k) ∘ χ') z ∂((inventoryMDP D).q (x, sSPolicy sS.1 sS.2 x)) :=
          add_le_add_right (lintegral_mono hle1) _
      _ = wLower (inventoryMDP D) + uTilde (inventoryMDP D) ((β ∘ k) ∘ χ') x := (hACOE' x).symm
      _ = wLower (inventoryMDP D) + uTilde (inventoryMDP D) β x := by rw [heq]
