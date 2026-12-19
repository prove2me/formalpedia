-- Prove2me | solution 1 for ProperEqExtensive.Sec5.planMixture_nash_proper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:23:06.061014+00:00
-- url     : https://prove2.me/submissions/7207485f-28f9-4530-8772-0d6e6ac44962

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_db.hex_20.Thm_ProperEqExtensive_Sec5_planMixture_seqProperBR
import Theorems.hex_5f.hex_c4.Thm_ProperEqExtensive_Sec5_planMixture_improve
import Theorems.hex_f0.hex_1e.Thm_ProperEqExtensive_Sec21_U_eq_ip_uvec
import Theorems.hex_2e.hex_43.Thm_ProperEqExtensive_theorem_4_2

namespace ProperEqExtensive.MNP

open ProperEqExtensive Filter Topology

/-- the normalized plan mixture `Σ_σ η^{π σ} b_σ / Σ_σ η^{π σ}` -/
noncomputable def mix {m : ℕ} (π : Fin m ≃ Fin m) (b : Fin m → Fin m → ℝ) (η : ℝ) :
    Fin m → ℝ := fun τ => (∑ σ, η ^ (π σ : ℕ) * b σ τ) / ∑ σ, η ^ (π σ : ℕ)

lemma Z_eq {m : ℕ} (π : Fin m ≃ Fin m) (η : ℝ) :
    ∑ σ, η ^ (π σ : ℕ) = ∑ k : Fin m, η ^ (k : ℕ) :=
  Equiv.sum_comp π (fun k => η ^ (k : ℕ))

lemma Zpos (T : TFDP) (π : Fin T.m ≃ Fin T.m) (η : ℝ) (hη : 0 < η) :
    0 < ∑ σ, η ^ (π σ : ℕ) :=
  Finset.sum_pos (fun k _ => pow_pos hη _) ⟨T.root, Finset.mem_univ _⟩

lemma ip_mix {m : ℕ} (u : Fin m → ℝ) (π : Fin m ≃ Fin m) (b : Fin m → Fin m → ℝ) (η : ℝ) :
    ip u (mix π b η) = (∑ σ, η ^ (π σ : ℕ) * ip u (b σ)) / ∑ σ, η ^ (π σ : ℕ) := by
  simp only [ip, mix, mul_div_assoc', Finset.mul_sum, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem part1 (Γ : EFG) (π : ∀ i, Fin (Γ.T i).m ≃ Fin (Γ.T i).m)
    (b : ∀ i, Fin (Γ.T i).m → Fin (Γ.T i).m → ℝ) (hb : ∀ i σ, b i σ ∈ (Γ.T i).pureThrough σ)
    (η : ℝ) (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    (hnd : ∀ i (π' : Fin (Γ.T i).m ≃ Fin (Γ.T i).m) (b' : Fin (Γ.T i).m → Fin (Γ.T i).m → ℝ),
      (∀ σ, b' σ ∈ (Γ.T i).pureThrough σ) →
      Γ.U i (Function.update (fun j => mix (π j) (b j) η) i (mix π' b' η)) ≤
        Γ.U i (fun j => mix (π j) (b j) η)) :
    Γ.IsEpsSeqProperEq (2 * η) (fun j => mix (π j) (b j) η) := by
  intro i
  set x : Γ.Profile := fun j => mix (π j) (b j) η with hx
  set u := Γ.uvec i x with hu
  have hdev' : ∀ (π' : Fin (Γ.T i).m ≃ Fin (Γ.T i).m) (b' : Fin (Γ.T i).m → Fin (Γ.T i).m → ℝ),
      (∀ σ, b' σ ∈ (Γ.T i).pureThrough σ) →
      ∑ σ, η ^ (π' σ : ℕ) * ip u (b' σ) ≤ ∑ σ, η ^ (π i σ : ℕ) * ip u (b i σ) := by
    intro π' b' hb'
    have h := hnd i π' b' hb'
    rw [(Sec21.U_eq_ip_uvec Γ i x (mix π' b' η)).1, (Sec21.U_eq_ip_uvec Γ i x (mix π' b' η)).2]
      at h
    have hxi : x i = mix (π i) (b i) η := rfl
    rw [hxi, ip_mix, ip_mix, Z_eq π', Z_eq (π i)] at h
    have hZ : 0 < ∑ k : Fin (Γ.T i).m, η ^ (k : ℕ) := by
      rw [← Z_eq (π i)]; exact Zpos (Γ.T i) (π i) η hη
    exact (div_le_div_iff_of_pos_right hZ).1 h
  have hgood : (∀ σ, ip u (b i σ) = (Γ.T i).ustar u σ) ∧
      ∀ σ σ', (Γ.T i).ustar u σ < (Γ.T i).ustar u σ' → π i σ' < π i σ := by
    by_contra hnot
    obtain ⟨π', b', hb', hlt⟩ := Sec5.planMixture_improve (Γ.T i) u (π i) (b i) (hb i) hnot
    have h1 := hdev' π' b' hb'
    have h2 := hlt η hη (by linarith)
    exact absurd h1 (not_le.2 h2)
  have hbr := (Sec5.planMixture_seqProperBR (Γ.T i) u).1 (π i) (b i)
    (fun σ => ⟨hb i σ, hgood.1 σ⟩) hgood.2 (2 * η) (by positivity) (by linarith)
  have h2 : 2 * η / 2 = η := by ring
  rw [h2] at hbr
  exact hbr

theorem part2 (Γ : EFG) (π : ∀ i, Fin (Γ.T i).m ≃ Fin (Γ.T i).m)
    (b : ∀ i, Fin (Γ.T i).m → Fin (Γ.T i).m → ℝ) (η0 : ℝ) (hη0 : 0 < η0)
    (hprop : ∀ η : ℝ, 0 < η → η < η0 → Γ.IsEpsSeqProperEq (2 * η) (fun j => mix (π j) (b j) η)) :
    Γ.IsNFProperEqPoint (fun i => b i ((π i).symm ⟨0, Fin.pos (Γ.T i).root⟩)) := by
  apply ((theorem_4_2).2 Γ _).1
  set ηt : ℕ → ℝ := fun t => η0 / ((t + 2 : ℕ) : ℝ) with hηt
  have hηt_pos : ∀ t, 0 < ηt t := fun t => div_pos hη0 (by positivity)
  have hηt_lt : ∀ t, ηt t < η0 := fun t => by
    rw [hηt]; simp only
    rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) < ((t + 2 : ℕ) : ℝ) := by push_cast; linarith [(t.cast_nonneg : (0:ℝ) ≤ t)]
    nlinarith
  have hηt_tend : Tendsto ηt atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat η0).comp (tendsto_add_atTop_nat 2)
    refine this.congr fun t => ?_
    simp [hηt, Function.comp]
  refine ⟨fun t => fun i => mix (π i) (b i) (ηt t), fun t => 2 * ηt t,
    fun t => by linarith [hηt_pos t], ?_, ?_, fun t => hprop (ηt t) (hηt_pos t) (hηt_lt t)⟩
  · simpa using hηt_tend.const_mul 2
  · rw [tendsto_pi_nhds]; intro i
    rw [tendsto_pi_nhds]; intro τ
    have hden : ∑ k : Fin (Γ.T i).m, (0:ℝ) ^ (k : ℕ) = 1 := by
      rw [Finset.sum_eq_single ⟨0, Fin.pos (Γ.T i).root⟩ (fun k _ hk => by
          have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
          exact zero_pow this) (by simp)]
      simp
    have hcont : ContinuousAt (fun η : ℝ => mix (π i) (b i) η τ) 0 := by
      unfold mix
      apply ContinuousAt.div
      · exact (continuous_finset_sum _ fun σ _ =>
          (continuous_pow _).mul continuous_const).continuousAt
      · exact (continuous_finset_sum _ fun σ _ => continuous_pow _).continuousAt
      · rw [Z_eq, hden]; norm_num
    have hval : mix (π i) (b i) 0 τ = b i ((π i).symm ⟨0, Fin.pos (Γ.T i).root⟩) τ := by
      unfold mix
      rw [Z_eq, hden, div_one]
      rw [Finset.sum_eq_single ((π i).symm ⟨0, Fin.pos (Γ.T i).root⟩)]
      · simp
      · intro σ _ hσ
        have : (π i σ : ℕ) ≠ 0 := by
          intro h
          apply hσ
          rw [Equiv.eq_symm_apply]; exact Fin.ext h
        rw [zero_pow this, zero_mul]
      · simp
    have := hcont.tendsto.comp hηt_tend
    rw [hval] at this
    exact this

theorem main (Γ : EFG) (π : ∀ i, Fin (Γ.T i).m ≃ Fin (Γ.T i).m)
    (b : ∀ i, Fin (Γ.T i).m → Fin (Γ.T i).m → ℝ) (hb : ∀ i σ, b i σ ∈ (Γ.T i).pureThrough σ) :
    (∀ η : ℝ, 0 < η → η ≤ 1 / 2 →
      (∀ i (π' : Fin (Γ.T i).m ≃ Fin (Γ.T i).m) (b' : Fin (Γ.T i).m → Fin (Γ.T i).m → ℝ),
        (∀ σ, b' σ ∈ (Γ.T i).pureThrough σ) →
        Γ.U i (Function.update (fun j => mix (π j) (b j) η) i (mix π' b' η)) ≤
          Γ.U i (fun j => mix (π j) (b j) η)) →
      Γ.IsEpsSeqProperEq (2 * η) (fun j => mix (π j) (b j) η)) ∧
    (∀ η0 : ℝ, 0 < η0 →
      (∀ η : ℝ, 0 < η → η < η0 →
        ∀ i (π' : Fin (Γ.T i).m ≃ Fin (Γ.T i).m) (b' : Fin (Γ.T i).m → Fin (Γ.T i).m → ℝ),
          (∀ σ, b' σ ∈ (Γ.T i).pureThrough σ) →
          Γ.U i (Function.update (fun j => mix (π j) (b j) η) i (mix π' b' η)) ≤
            Γ.U i (fun j => mix (π j) (b j) η)) →
      Γ.IsNFProperEqPoint (fun i => b i ((π i).symm ⟨0, Fin.pos (Γ.T i).root⟩))) := by
  refine ⟨fun η hη hη2 hnd => part1 Γ π b hb η hη hη2 hnd, fun η0 hη0 hnd => ?_⟩
  refine part2 Γ π b (min η0 (1 / 2)) (lt_min hη0 (by norm_num)) fun η hη hlt => ?_
  exact part1 Γ π b hb η hη (le_of_lt (lt_of_lt_of_le hlt (min_le_right _ _)))
    (hnd η hη (lt_of_lt_of_le hlt (min_le_left _ _)))

end ProperEqExtensive.MNP

open ProperEqExtensive in
theorem solution (Γ : EFG) (π : ∀ i, Fin (Γ.T i).m ≃ Fin (Γ.T i).m)
    (b : ∀ i, Fin (Γ.T i).m → Fin (Γ.T i).m → ℝ) (hb : ∀ i σ, b i σ ∈ (Γ.T i).pureThrough σ) :
    (∀ η : ℝ, 0 < η → η ≤ 1 / 2 →
      (∀ i (π' : Fin (Γ.T i).m ≃ Fin (Γ.T i).m) (b' : Fin (Γ.T i).m → Fin (Γ.T i).m → ℝ),
        (∀ σ, b' σ ∈ (Γ.T i).pureThrough σ) →
        Γ.U i (Function.update
            (fun j τ => (∑ σ, η ^ (π j σ : ℕ) * b j σ τ) / ∑ σ, η ^ (π j σ : ℕ)) i
            (fun τ => (∑ σ, η ^ (π' σ : ℕ) * b' σ τ) / ∑ σ, η ^ (π' σ : ℕ))) ≤
          Γ.U i (fun j τ => (∑ σ, η ^ (π j σ : ℕ) * b j σ τ) / ∑ σ, η ^ (π j σ : ℕ))) →
      Γ.IsEpsSeqProperEq (2 * η)
        (fun j τ => (∑ σ, η ^ (π j σ : ℕ) * b j σ τ) / ∑ σ, η ^ (π j σ : ℕ))) ∧
    (∀ η0 : ℝ, 0 < η0 →
      (∀ η : ℝ, 0 < η → η < η0 →
        ∀ i (π' : Fin (Γ.T i).m ≃ Fin (Γ.T i).m) (b' : Fin (Γ.T i).m → Fin (Γ.T i).m → ℝ),
          (∀ σ, b' σ ∈ (Γ.T i).pureThrough σ) →
          Γ.U i (Function.update
              (fun j τ => (∑ σ, η ^ (π j σ : ℕ) * b j σ τ) / ∑ σ, η ^ (π j σ : ℕ)) i
              (fun τ => (∑ σ, η ^ (π' σ : ℕ) * b' σ τ) / ∑ σ, η ^ (π' σ : ℕ))) ≤
            Γ.U i (fun j τ => (∑ σ, η ^ (π j σ : ℕ) * b j σ τ) / ∑ σ, η ^ (π j σ : ℕ))) →
      Γ.IsNFProperEqPoint (fun i => b i ((π i).symm ⟨0, Fin.pos (Γ.T i).root⟩))) :=
  ProperEqExtensive.MNP.main Γ π b hb
