-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.torus_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:32:13.873152+00:00
-- url     : https://prove2.me/submissions/afe15f55-06ba-4203-810e-1a7ee81c4f6e

import Mathlib
import Definitions.hex_30.hex_f7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_SeamDefs
import Definitions.hex_f0.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RaTpowSinglePow
import Theorems.hex_5a.hex_db.Thm_CrystallineSemistableComparison_Pb_ra_tpow_add
import Theorems.hex_ff.hex_2e.Thm_CrystallineSemistableComparison_Pb_ra_tpow_single_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {n : ℕ}
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution [IsDomain R] (t : Fin (n + 1) → Rˣ) (i : Fin (n + 2)) :
    ∃ w ∈ torusS K t (Finset.univ.erase i), w ≠ 0 ∧
      ∀ x ∈ torusS K t Finset.univ, ∃ N : ℕ, w ^ N * x ∈ torusS K t (Finset.univ.erase i) := by
  classical
  have hscale : ∀ (A : Subalgebra K R) (w : R), w ∈ A → (∀ m, ∃ N : ℕ, w ^ N * tpow t m ∈ A) →
      ∀ x ∈ torusS K t Finset.univ, ∃ N : ℕ, w ^ N * x ∈ A := by
    intro A w hw hgen x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨m, _, rfl⟩ := hx
      exact hgen m
    | algebraMap c => exact ⟨0, by simpa using A.algebraMap_mem c⟩
    | add x y _ _ hx hy =>
      obtain ⟨N1, h1⟩ := hx
      obtain ⟨N2, h2⟩ := hy
      refine ⟨N1 + N2, ?_⟩
      have : w ^ (N1 + N2) * (x + y) = w ^ N2 * (w ^ N1 * x) + w ^ N1 * (w ^ N2 * y) := by ring
      rw [this]
      exact add_mem (mul_mem (pow_mem hw _) h1) (mul_mem (pow_mem hw _) h2)
    | mul x y _ _ hx hy =>
      obtain ⟨N1, h1⟩ := hx
      obtain ⟨N2, h2⟩ := hy
      refine ⟨N1 + N2, ?_⟩
      have : w ^ (N1 + N2) * (x * y) = (w ^ N1 * x) * (w ^ N2 * y) := by ring
      rw [this]
      exact mul_mem h1 h2
  have hne : ∀ z : ℤ, ∀ k, tpow t (Pi.single k z) ≠ 0 := fun z k => by unfold tpow; exact Units.ne_zero _
  induction i using Fin.cases with
  | zero =>
    have hS : ∀ i : Fin (n + 1), i.succ ∈ Finset.univ.erase (0 : Fin (n + 2)) := fun i =>
      Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩
    refine ⟨tpow t (Pi.single 0 (-1)), tpow_mem_torusS t _ _ ⟨fun i hi => absurd (hS i) hi, fun _ => by simp⟩,
      hne _ _, hscale _ _ (tpow_mem_torusS t _ _ ⟨fun i hi => absurd (hS i) hi, fun _ => by simp⟩) fun m => ?_⟩
    refine ⟨(∑ k, m k).toNat, ?_⟩
    rw [ra_tpow_single_pow, ← ra_tpow_add]
    refine tpow_mem_torusS t _ _ ⟨fun i hi => absurd (hS i) hi, fun _ => ?_⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true]
    omega
  | succ k =>
    have h0 : (0 : Fin (n + 2)) ∈ Finset.univ.erase k.succ :=
      Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero k).symm, Finset.mem_univ _⟩
    have hk : ∀ i : Fin (n + 1), i.succ ∉ Finset.univ.erase k.succ → i = k := fun i hi => by
      by_contra h
      exact hi (Finset.mem_erase.mpr ⟨fun h' => h (Fin.succ_inj.mp h'), Finset.mem_univ _⟩)
    have hw : tpow t (Pi.single k 1) ∈ torusS K t (Finset.univ.erase k.succ) := by
      rw [ra_tpow_single, zpow_one]
      exact t_mem_torusS t _ h0 k
    refine ⟨tpow t (Pi.single k 1), hw, hne _ _, hscale _ _ hw fun m => ⟨(-m k).toNat, ?_⟩⟩
    rw [ra_tpow_single_pow, ← ra_tpow_add]
    refine tpow_mem_torusS t _ _ ⟨fun i hi => ?_, fun h => absurd h0 h⟩
    obtain rfl := hk i hi
    simp only [Pi.add_apply, Pi.single_eq_same]
    omega
end CrystallineSemistableComparison.Pb
