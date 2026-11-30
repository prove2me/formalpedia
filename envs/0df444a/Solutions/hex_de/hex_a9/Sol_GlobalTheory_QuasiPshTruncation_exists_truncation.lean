-- Prove2me | solution 1 for GlobalTheory.QuasiPshTruncation.exists_truncation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:22:55.67877+00:00
-- url     : https://prove2.me/submissions/6f247fb7-1485-46ff-a02a-dd49fe6c905f

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_f0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAbsOfLeAbs
import Definitions.hex_5b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshExtensionOffClosedSet
import Theorems.hex_d7.hex_77.Thm_P2M_GlobalTheory_QuasiPshTruncation_two_le_inf__f404735dec91
import Theorems.hex_26.hex_8a.Thm_GlobalTheory_QuasiPshTruncation_levi_add_const
import Theorems.hex_eb.hex_c2.Thm_GlobalTheory_QuasiPshTruncation_levi_nonneg_add_comp
import Theorems.hex_c8.hex_0d.Thm_GlobalTheory_QuasiPshTruncation_regMax_slice
import Theorems.hex_c8.hex_c6.Thm_GlobalTheory_RegularisedMaxTwo_exists_regMaxTwo
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.QuasiPshTruncation
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Filter Topology
open scoped ContDiff
noncomputable section
variable {ι : Type*} [Fintype ι]
namespace GlobalTheory.QuasiPshTruncation
theorem _root_.solution : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas e X) (Om : LocPot X) (Z : Set X) (u : X → ℝ) (M : ℝ), 2 ≤ M → IsClosed Z →
    IsPotential A Om → IsPsh A Om → A.SmoothOn Zᶜ u → (∀ x ∈ Zᶜ, u x ≤ 0) →
    (∀ x j, ∀ y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' (Om.U x ∩ Zᶜ), ∀ w : Fin e → ℂ,
      0 ≤ levi ((fun z => Om.φ x z + u z) ∘ (A.chart j).symm) y w) →
    (∀ a : ℝ, closure {x | x ∈ Zᶜ ∧ -a ≤ u x} ⊆ Zᶜ) →
    ∃ (v : X → ℝ) (η : ℝ), A.Smooth v ∧ IsPsh A (Om + LocPot.ofFun v) ∧
      (∀ x, -M ≤ v x ∧ v x ≤ 0) ∧ 0 ≤ η ∧ η ≤ 1 / 4 ∧
      (∀ x ∈ Zᶜ, -M + 2 ≤ u x → v x = u x - η) ∧ ∀ x ∈ Zᶜ, u x - η ≤ v x := by
  intro e X _ _ _ A Om Z u M hM hZ hpot hpsh hsm hneg hlevi hcl
  obtain ⟨m, hmC, hmconv, hmmono, hmb, hm1, hm2, hmtr⟩ :=
    GlobalTheory.RegularisedMaxTwo.exists_regMaxTwo (1 / 4) (by norm_num)
  set c : ℝ := -M + 1 with hc
  set G : ℝ → ℝ := fun t => m (t, c) - 1 / 4 with hG
  obtain ⟨hGC, hG1, hG1', hG2⟩ := regMax_slice hmC hmconv hmmono hmtr c (1 / 4)
  have hGC2 : ContDiff ℝ 2 G := hGC.of_le two_le_inf'
  have hGlow : ∀ t, t + 1 / 2 ≤ c → G t = c - 1 / 4 := by
    intro t ht
    simp only [hG]
    rw [hm2 t c (by linarith)]
  classical
  let v : X → ℝ := fun x => if x ∈ Z then c - 1 / 4 else G (u x)
  set K := closure {x | x ∈ Zᶜ ∧ -M ≤ u x} with hKdef
  have hK : K ⊆ Zᶜ := hcl M
  have hKc : IsOpen Kᶜ := isClosed_closure.isOpen_compl
  have hvK : ∀ x ∈ Kᶜ, v x = c - 1 / 4 := by
    intro x hx
    by_cases hxZ : x ∈ Z
    · simp [v, hxZ]
    · have hux : u x < -M := by
        by_contra h
        push_neg at h
        exact hx (subset_closure ⟨hxZ, h⟩)
      simp only [v, hxZ, if_false]
      exact hGlow _ (by linarith)
  have hvZ : ∀ x ∈ Zᶜ, v x = G (u x) := by
    intro x hx
    have hx' : x ∉ Z := hx
    simp [v, hx']
  refine ⟨v, 1 / 4, ?_, ?_, ?_, by norm_num, le_rfl, ?_, ?_⟩
  · intro j y hy
    apply ContDiffAt.contDiffWithinAt
    have hyt : y ∈ (A.chart j).target := hy.1
    by_cases hp : (A.chart j).symm y ∈ Z
    · have hO := (A.chart j).isOpen_inter_preimage_symm hKc
      have hyO : y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' Kᶜ :=
        ⟨hyt, fun h => hK h hp⟩
      have hev : (v ∘ (A.chart j).symm) =ᶠ[𝓝 y] fun _ => c - 1 / 4 := by
        filter_upwards [hO.mem_nhds hyO] with y' hy' using hvK _ hy'.2
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hO := (A.chart j).isOpen_inter_preimage_symm hZ.isOpen_compl
      have hyO : y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' Zᶜ := ⟨hyt, hp⟩
      have hu : ContDiffAt ℝ ∞ (u ∘ (A.chart j).symm) y := (hsm j).contDiffAt (hO.mem_nhds hyO)
      have hev : (v ∘ (A.chart j).symm) =ᶠ[𝓝 y] G ∘ (u ∘ (A.chart j).symm) := by
        filter_upwards [hO.mem_nhds hyO] with y' hy' using hvZ _ hy'.2
      exact (hGC.contDiffAt.comp y hu).congr_of_eventuallyEq hev
  · intro x j y hy w
    have hyt : y ∈ (A.chart j).target := hy.1
    have hyU : (A.chart j).symm y ∈ Om.U x := hy.2.1
    have hOφ := (A.chart j).isOpen_inter_preimage_symm (Om.isOpen_U x)
    have hφ : ContDiffAt ℝ 2 (Om.φ x ∘ (A.chart j).symm) y :=
      ((hpot.1 x j).contDiffAt (hOφ.mem_nhds ⟨hyt, hyU⟩)).of_le two_le_inf'
    have hφ0 : 0 ≤ levi (Om.φ x ∘ (A.chart j).symm) y w := hpsh x j y ⟨hyt, hyU⟩ w
    show 0 ≤ levi ((fun z => Om.φ x z + v z) ∘ (A.chart j).symm) y w
    by_cases hp : (A.chart j).symm y ∈ Z
    · have hO := (A.chart j).isOpen_inter_preimage_symm hKc
      have hyO : y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' Kᶜ :=
        ⟨hyt, fun h => hK h hp⟩
      have hev : ((fun z => Om.φ x z + v z) ∘ (A.chart j).symm) =ᶠ[𝓝 y]
          fun z => (Om.φ x ∘ (A.chart j).symm) z + (c - 1 / 4) := by
        filter_upwards [hO.mem_nhds hyO] with y' hy'
        simp only [Function.comp_apply, hvK _ hy'.2]
      rw [levi_congr hev, levi_add_const]
      exact hφ0
    · have hO := (A.chart j).isOpen_inter_preimage_symm hZ.isOpen_compl
      have hyO : y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' Zᶜ := ⟨hyt, hp⟩
      have hu : ContDiffAt ℝ 2 (u ∘ (A.chart j).symm) y :=
        ((hsm j).contDiffAt (hO.mem_nhds hyO)).of_le two_le_inf'
      have hev : ((fun z => Om.φ x z + v z) ∘ (A.chart j).symm) =ᶠ[𝓝 y]
          fun z => (Om.φ x ∘ (A.chart j).symm) z + G ((u ∘ (A.chart j).symm) z) := by
        filter_upwards [hO.mem_nhds hyO] with y' hy'
        simp only [Function.comp_apply, hvZ _ hy'.2]
      rw [levi_congr hev]
      exact levi_nonneg_add_comp hφ hu hGC2 (hG1 _) (hG1' _) (hG2 _) hφ0
        (hlevi x j y ⟨hyt, hyU, hp⟩ w)
  · intro x
    by_cases hx : x ∈ Z
    · simp only [v, hx, if_true]
      constructor <;> linarith
    · simp only [v, hx, if_false, hG]
      have hb := hmb (u x) c
      have hu := hneg x hx
      have hmx : max (u x) c ≤ 0 := max_le hu (by linarith)
      constructor
      · linarith [le_max_right (u x) c, hb.1]
      · linarith [hb.2]
  · intro x hx hux
    rw [hvZ x hx]
    simp only [hG]
    rw [hm1 (u x) c (by linarith)]
  · intro x hx
    rw [hvZ x hx]
    simp only [hG]
    linarith [le_max_left (u x) c, (hmb (u x) c).1]
end GlobalTheory.QuasiPshTruncation
