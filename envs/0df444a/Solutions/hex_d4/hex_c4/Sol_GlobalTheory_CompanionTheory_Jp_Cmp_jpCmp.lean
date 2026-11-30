-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Cmp.jpCmp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:42:16.924312+00:00
-- url     : https://prove2.me/submissions/0aff8f85-fd9e-4ced-9ae6-03be2102ccda

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_22.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformBoundednessStatement
import Definitions.hex_a9.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReductionUniqueUpToParabolicStatement
import Definitions.hex_72.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelSquareCongruenceConjugationStatement
import Definitions.hex_d7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueUpperUnipotentLiftStatement
import Definitions.hex_95.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReductionCorankEqRankLowerLeftStatement
import Definitions.hex_bf.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicDoubleCosetOfEqualCorankStatement
import Definitions.hex_6f.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageOverMaximalCompactResidueStatement
import Definitions.hex_6a.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageInvariantRightTranslationStatement
import Definitions.hex_75.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardRankLowerLeftEqLowerRightStatement
import Definitions.hex_eb.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardFixedLowerRightBlockStatement
import Definitions.hex_3c.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardCompletionsToFullRankStatement
import Definitions.hex_80.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardRankCompletionSymmetryStatement
import Definitions.hex_2e.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactnessStatement
import Theorems.hex_aa.hex_de.Thm_GlobalTheory_CompanionTheory_Jp_Cmp_red_unique
import Theorems.hex_cf.hex_fc.Thm_GlobalTheory_CompanionTheory_Jp_Cmp_twist_gam
import Theorems.hex_f3.hex_f5.Thm_GlobalTheory_CompanionTheory_Jp_Cmp_twist_low
import Theorems.hex_0f.hex_cc.Thm_GlobalTheory_CompanionTheory_Jp_Cmp_red_rank
import Theorems.hex_5b.hex_b0.Thm_GlobalTheory_CompanionTheory_Jp_Cmp_dbl
import Theorems.hex_89.hex_ed.Thm_GlobalTheory_CompanionTheory_Jp_Cmp_avg_res
import Theorems.hex_44.hex_14.Thm_GlobalTheory_CompanionTheory_Jp_Cmp_avg_right
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_CompanionTheory_Jp_Cmp_red_mul
import Theorems.hex_e1.hex_02.Thm_GlobalTheory_CompanionTheory_Jp_Cmp_iD_mul_low
import Theorems.hex_f5.hex_04.Thm_GlobalTheory_CompanionTheory_Jp_Cmp_low_mul
import Theorems.hex_04.hex_ad.Thm_GlobalTheory_CompanionTheory_Jp_Cmp_avg_lin
import Theorems.hex_e2.hex_e6.Thm_GlobalTheory_CompanionTheory_Jp_Cmp_sum_weight
import Theorems.hex_d6.hex_c2.Thm_GlobalTheory_CompanionTheory_Jp_RedUnique_red_unique
import Theorems.hex_03.hex_b8.Thm_GlobalTheory_CompanionTheory_Jp_Twist_twist_gam
import Theorems.hex_45.hex_4d.Thm_GlobalTheory_CompanionTheory_Jp_twist_low


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Cmp
namespace GlobalTheory.CompanionTheory.Jp.Cmp
theorem _root_.solution : JpCmp := by
  intro O L _ _ _ _ _ _ _ n ϖ hϖ w hw Ψ hΨ T hT
  classical
  haveI := Fintype.ofFinite (GL (Ix n) (IsLocalRing.ResidueField O))
  have hinv : ∀ κ h, IsRed (O := O) w κ h → Ψ h = Ψ (T κ) := by
    intro κ h hr
    obtain ⟨a, d, b, e⟩ := red_unique O L n w κ (T κ) h (hT κ) hr
    rw [e, hΨ]
  have hγ : ∀ κ, ∀ γ ∈ Gam2 (n := n) ϖ, Ψ (T (κ * γ)) = Ψ (T κ) := by
    intro κ γ hg
    obtain ⟨j', e, r⟩ := twist_gam O L n ϖ hϖ w hw γ hg
    have := red_mul (hT κ) e
    rw [r, mul_one] at this
    exact (hinv _ _ this).symm
  have hx : ∀ x : GL (Ix n) (IsLocalRing.ResidueField O), x.1.toBlocks₁₂ = 0 →
      avgK ϖ (fun κ => Ψ (T κ * x)) = avgK ϖ (fun κ => Ψ (T κ)) := by
    intro x hl
    obtain ⟨j, j', e, r⟩ := twist_low O L n ϖ hϖ w hw x hl
    have h1 : (fun κ => Ψ (T κ * x)) = fun κ => Ψ (T (κ * j)) := by
      funext κ
      have := red_mul (hT κ) e
      rw [r] at this
      exact hinv _ _ this
    rw [h1]
    exact avg_right O n ϖ (fun κ => Ψ (T κ)) hγ j
  set Pm : Finset (GL (Ix n) (IsLocalRing.ResidueField O)) := Finset.univ.filter (fun x => x.1.toBlocks₁₂ = 0) with hPm
  have hmem : ∀ x, x ∈ Pm ↔ x.1.toBlocks₁₂ = 0 := by simp [hPm]
  have hN : (Pm.card : ℂ) ≠ 0 := by
    have : (1 : GL (Ix n) (IsLocalRing.ResidueField O)) ∈ Pm := by
      rw [hmem]; simp [← fromBlocks_one]
    exact_mod_cast (Finset.card_pos.2 ⟨_, this⟩).ne'
  let Φ : GL (Ix n) (IsLocalRing.ResidueField O) → ℂ := fun g => (Pm.card : ℂ)⁻¹ * ∑ x ∈ Pm, Ψ (g * x)
  have hΦavg : avgK ϖ (fun κ => Φ (T κ)) = avgK ϖ (fun κ => Ψ (T κ)) := by
    have := avg_lin hϖ Pm (Pm.card : ℂ)⁻¹ (fun x κ => Ψ (T κ * x))
    simp only [Φ]
    rw [this, Finset.sum_congr rfl (fun x h => hx x ((hmem x).1 h))]
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hΦ : ∀ g₁ g₂, iD g₁ = iD g₂ → Φ g₂ = Φ g₁ := by
    intro g₁ g₂ e
    obtain ⟨a, d, b, x₀, h0, rfl⟩ := dbl _ n g₁ g₂ e
    simp only [Φ]
    congr 1
    have hinj : Set.InjOn (fun x => x₀ * x) (Pm : Set _) := fun _ _ _ _ h => mul_left_cancel h
    have him : Pm.image (fun x => x₀ * x) = Pm := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro y hy
        obtain ⟨x, hxm, rfl⟩ := Finset.mem_image.1 hy
        exact (hmem _).2 (low_mul _ _ h0 ((hmem _).1 hxm))
      · rw [Finset.card_image_of_injOn hinj]
    conv_rhs => rw [← him]
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_assoc, mul_assoc, hΨ]
  let f : ℕ → ℂ := fun i => if h : ∃ g, iD g = i then Φ h.choose else 0
  have hf : ∀ g, Φ g = f (iD g) := by
    intro g
    have h : ∃ g', iD g' = iD g := ⟨g, rfl⟩
    simp only [f, dif_pos h]
    exact hΦ _ _ h.choose_spec
  have hnum : sumG (fun g => (Fintype.card (IsLocalRing.ResidueField O) : ℂ) ^ (2 * n * iD g) * Ψ g) =
      sumG (fun g => (Fintype.card (IsLocalRing.ResidueField O) : ℂ) ^ (2 * n * iD g) * Φ g) := by
    unfold sumG
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    have h1 : ∀ x ∈ Pm, ∑ g, (Fintype.card (IsLocalRing.ResidueField O) : ℂ) ^ (2 * n * iD g) * Ψ (g * x) =
        ∑ g, (Fintype.card (IsLocalRing.ResidueField O) : ℂ) ^ (2 * n * iD g) * Ψ g := by
      intro x hxm
      rw [← Equiv.sum_comp (Equiv.mulRight x) (fun g => (Fintype.card (IsLocalRing.ResidueField O) : ℂ) ^ (2 * n * iD g) * Ψ g)]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [Equiv.coe_mulRight]
      rw [iD_mul_low g x ((hmem x).1 hxm)]
    simp only [Φ]
    have h2 : ∑ g, (Fintype.card (IsLocalRing.ResidueField O) : ℂ) ^ (2 * n * iD g) * ((Pm.card : ℂ)⁻¹ * ∑ x ∈ Pm, Ψ (g * x)) =
        (Pm.card : ℂ)⁻¹ * ∑ x ∈ Pm, ∑ g, (Fintype.card (IsLocalRing.ResidueField O) : ℂ) ^ (2 * n * iD g) * Ψ (g * x) := by
      rw [Finset.sum_comm (s := Pm), Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.mul_sum]
      ring
    rw [h2, Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hq : ((Fintype.card (IsLocalRing.ResidueField O) : ℂ) ^ (n * n)) ≠ 0 := by
    have : (Fintype.card (IsLocalRing.ResidueField O)) ≠ 0 := Fintype.card_ne_zero
    exact pow_ne_zero _ (by exact_mod_cast this)
  have hL : avgK ϖ (fun κ => Ψ (T κ)) = sumG (fun h : GL (Ix n) (IsLocalRing.ResidueField O) => f (lowerLeftBlock h).rank) /
      (Nat.card (GL (Ix n) (IsLocalRing.ResidueField O)) : ℂ) := by
    rw [← hΦavg, ← avg_res O n ϖ hϖ (fun h : GL (Ix n) (IsLocalRing.ResidueField O) => f (lowerLeftBlock h).rank)]
    congr 1
    funext κ
    rw [hf, red_rank O L n ϖ hϖ w hw κ _ (hT κ)]
  have hden := sum_weight (k := IsLocalRing.ResidueField O) n (fun _ => 1)
  have hone : sumG (fun _ : GL (Ix n) (IsLocalRing.ResidueField O) => (1 : ℂ)) =
      (Nat.card (GL (Ix n) (IsLocalRing.ResidueField O)) : ℂ) := by
    unfold sumG
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Nat.card_eq_fintype_card]
  simp only [mul_one] at hden
  rw [hL, hnum, hden, hone]
  have hw2 : sumG (fun g => (Fintype.card (IsLocalRing.ResidueField O) : ℂ) ^ (2 * n * iD g) * Φ g) =
      sumG (fun g : GL (Ix n) (IsLocalRing.ResidueField O) => (Fintype.card (IsLocalRing.ResidueField O) : ℂ) ^ (2 * n * iD g) * f (iD g)) := by
    unfold sumG
    exact finsum_congr fun g => by beta_reduce; rw [hf]
  rw [hw2, sum_weight]
  field_simp
end GlobalTheory.CompanionTheory.Jp.Cmp
