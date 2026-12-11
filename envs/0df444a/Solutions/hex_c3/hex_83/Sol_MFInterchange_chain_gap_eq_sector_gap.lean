-- Prove2me | solution 1 for MFInterchange.chain_gap_eq_sector_gap
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T03:52:22.806246+00:00
-- url     : https://prove2.me/submissions/1d2933f1-6f16-4b40-8fac-a7551da9a91a

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy
import Theorems.hex_9d.hex_ce.Thm_MFInterchange_lemma_2_4
import Theorems.hex_03.hex_76.Thm_MFInterchange_corollary_3_4
import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections

open Matrix Filter Topology

namespace CGAux
open MFInterchange

theorem Q_one (d n : ℕ) : Q (d := d) n 1 = 1 := by
  show tensorPow n (1 : Matrix (Fin d) (Fin d) ℂ) = 1
  ext x y
  simp only [tensorPow, of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem P_one (d n : ℕ) : P d (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x y
  simp only [P, QAlgorithms.Schur.tensorPermutation, of_apply, Matrix.one_apply,
    Equiv.Perm.one_symm, Equiv.Perm.coe_one, Function.comp_id]
  by_cases h : x = y <;> simp [h]

theorem Ad_eq_joint (d n : ℕ) : Ad d n = commJoint d n := by
  ext X
  simp only [Ad, commSn, commSU, commJoint, Submodule.mem_inf, Subalgebra.mem_toSubmodule,
    Subalgebra.mem_centralizer_iff, Set.forall_mem_range, Prod.forall]
  constructor
  · rintro ⟨h1, h2⟩ U σ
    rw [mul_assoc, h1 σ, ← mul_assoc, h2 U, mul_assoc]
  · intro h
    refine ⟨fun σ => ?_, fun U => ?_⟩
    · simpa [Q_one] using h 1 σ
    · simpa [P_one] using h U 1

noncomputable def Φ {d n : ℕ} (c : Omega d n → ℂ) : Op d n := ∑ lam, c lam • Pi lam

theorem Pi_mul_Φ {d n : ℕ} (c : Omega d n → ℂ) (μ : Omega d n) :
    Pi μ * Φ c = c μ • Pi μ := by
  unfold Φ
  rw [Finset.mul_sum, Finset.sum_eq_single μ]
  · rw [Matrix.mul_smul]
    have : Pi μ * Pi μ = Pi μ := (KWSpectrum.Estimator.eq_2_4_projections μ).2.2.1
    rw [this]
  · intro b _ hb
    rw [Matrix.mul_smul]
    have := (KWSpectrum.Estimator.eq_2_4_projections μ).2.2.2.1 b hb
    simp only [Pi] at this ⊢
    rw [this, smul_zero]
  · intro h; exact absurd (Finset.mem_univ μ) h

theorem Φ_inj {d n : ℕ} {c c' : Omega d n → ℂ} (h : Φ c = Φ c') : c = c' := by
  funext μ
  have h1 := Pi_mul_Φ c μ
  rw [h, Pi_mul_Φ c' μ] at h1
  have hne : Pi μ ≠ 0 := (KWSpectrum.Estimator.eq_2_4_projections μ).1
  by_contra hc
  apply hne
  have := congrArg (fun M => (c μ - c' μ)⁻¹ • M) (sub_eq_zero.2 h1.symm)
  simp only [← sub_smul, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hc), one_smul, smul_zero] at this
  exact this

theorem Φ_smul {d n : ℕ} (a : ℂ) (c : Omega d n → ℂ) : Φ (a • c) = a • Φ c := by
  unfold Φ; rw [Finset.smul_sum]; simp [smul_smul]

theorem mem_Ad_iff {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (X : Op d n) :
    X ∈ Ad d n ↔ ∃ c, Φ c = X := by
  rw [Ad_eq_joint, lemma_2_4 d n hd hn, Submodule.mem_span_range_iff_exists_fun]
  rfl

theorem Lloc_Φ {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (G : GellMann d) (β : ℝ) (hβ : 0 < β)
    (c : Omega d n → ℂ) : Lloc G β n (Φ c) = Φ (chain G β n *ᵥ c) := by
  have h1 := (corollary_3_4 d n hd hn G β hβ).1
  unfold Φ
  rw [map_sum]
  simp only [map_smul, h1, Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun μ _ => ?_
  rw [mul_comm]

end CGAux

open MFInterchange CGAux

theorem solution (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (G : GellMann d) (β : ℝ)
    (hβ : 0 < β) :
    DaviesMFHeis.matGap (chain G β n) = DaviesMFHeis.gapOn (Lloc G β n) (Ad d n) := by
  have key : DaviesMFHeis.eigsOn (Matrix.toLin' (chain G β n)) ⊤ =
      DaviesMFHeis.eigsOn (Lloc G β n) (Ad d n) := by
    ext μ
    simp only [DaviesMFHeis.eigsOn, Submodule.mem_top, true_and, Set.mem_ofPred_eq,
      Matrix.toLin'_apply]
    constructor
    · rintro ⟨v, hv0, hv⟩
      refine ⟨Φ v, (mem_Ad_iff hd hn _).2 ⟨v, rfl⟩, ?_, ?_⟩
      · intro h
        apply hv0
        have : Φ v = Φ (0 : Omega d n → ℂ) := by rw [h]; unfold Φ; simp
        exact Φ_inj this
      · rw [Lloc_Φ hd hn G β hβ, hv, Φ_smul]
    · rintro ⟨X, hX, hX0, hL⟩
      obtain ⟨c, rfl⟩ := (mem_Ad_iff hd hn X).1 hX
      refine ⟨c, ?_, ?_⟩
      · rintro rfl; apply hX0; unfold Φ; simp
      · apply Φ_inj
        rw [← Lloc_Φ hd hn G β hβ, hL, Φ_smul]
  unfold DaviesMFHeis.matGap DaviesMFHeis.gap DaviesMFHeis.gapOn
  rw [key]
