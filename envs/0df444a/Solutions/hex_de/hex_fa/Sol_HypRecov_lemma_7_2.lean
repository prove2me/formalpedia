-- Prove2me | solution 1 for HypRecov.lemma_7_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:35:43.709434+00:00
-- url     : https://prove2.me/submissions/09dd4816-6f56-4699-9c89-a087c90d6ea0

import Mathlib
import Definitions.hex_fb.hex_c4.Def_HypRecov_crisp
import Definitions.hex_dc.hex_77.Def_HypRecov_cutW
import Definitions.hex_3b.hex_11.Def_HypRecov_lam

open HypRecov

namespace HypRecov.FC72

/-- `sInf` of the values of `f` over separating sets is `< k` iff some separating set has value `< k`
(for `u ≠ v`, the set `{u}` separates, so the infimum is attained). -/
theorem sInf_sep_lt_iff {n : ℕ} (f : Finset (Fin n) → ℕ) {u v : Fin n} (huv : u ≠ v) (k : ℕ) :
    sInf {c : ℕ | ∃ S : Finset (Fin n), (u ∈ S ↔ v ∉ S) ∧ f S = c} < k ↔
      ∃ S : Finset (Fin n), (u ∈ S ↔ v ∉ S) ∧ f S < k := by
  have hne : {c : ℕ | ∃ S : Finset (Fin n), (u ∈ S ↔ v ∉ S) ∧ f S = c}.Nonempty := by
    refine ⟨f {u}, {u}, ?_, rfl⟩
    simp [Finset.mem_singleton, Ne.symm huv]
  constructor
  · intro h
    obtain ⟨S, hS, hc⟩ := Nat.sInf_mem hne
    exact ⟨S, hS, hc ▸ h⟩
  · rintro ⟨S, hS, hlt⟩
    exact lt_of_le_of_lt (Nat.sInf_le ⟨S, hS, rfl⟩) hlt

theorem lam_lt_iff {n : ℕ} (E : Finset (Finset (Fin n))) {u v : Fin n} (huv : u ≠ v) (k : ℕ) :
    lam E u v < k ↔ ∃ S : Finset (Fin n), (u ∈ S ↔ v ∉ S) ∧ cut E S < k :=
  sInf_sep_lt_iff (cut E) huv k

theorem lamW_lt_iff {n : ℕ} (H : List (Finset (Fin n) × ℕ)) {u v : Fin n} (huv : u ≠ v) (k : ℕ) :
    lamW H u v < k ↔ ∃ S : Finset (Fin n), (u ∈ S ↔ v ∉ S) ∧ cutW H S < k :=
  sInf_sep_lt_iff (cutW H) huv k

theorem mem_crisp_iff {n : ℕ} (E : Finset (Finset (Fin n))) (k : ℕ) (e : Finset (Fin n)) :
    e ∈ crisp E k ↔ ∃ S : Finset (Fin n), cut E S < k ∧ e ∈ bdry E S := by
  simp [crisp]

/-- An edge `e` meets both sides of `S` iff two distinct vertices of `e` are separated by `S`. -/
theorem crosses_iff {n : ℕ} (e S : Finset (Fin n)) :
    ((e ∩ S).Nonempty ∧ (e \ S).Nonempty) ↔ ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ (u ∈ S ↔ v ∉ S) := by
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    rw [Finset.mem_inter] at ha
    rw [Finset.mem_sdiff] at hb
    refine ⟨a, ha.1, b, hb.1, ?_, ⟨fun _ => hb.2, fun _ => ha.2⟩⟩
    rintro rfl; exact hb.2 ha.2
  · rintro ⟨u, hu, v, hv, -, h⟩
    by_cases huS : u ∈ S
    · exact ⟨⟨u, Finset.mem_inter.2 ⟨hu, huS⟩⟩, ⟨v, Finset.mem_sdiff.2 ⟨hv, h.1 huS⟩⟩⟩
    · have hvS : v ∈ S := by by_contra hvS; exact huS (h.2 hvS)
      exact ⟨⟨v, Finset.mem_inter.2 ⟨hv, hvS⟩⟩, ⟨u, Finset.mem_sdiff.2 ⟨hu, huS⟩⟩⟩

/-- Exact filtering, first part, for any edge `e ∈ E` (no size assumption needed). -/
theorem mem_crisp_iff_lam {n : ℕ} (E : Finset (Finset (Fin n))) (k : ℕ) (e : Finset (Fin n))
    (he : e ∈ E) :
    e ∈ crisp E k ↔ ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ lam E u v < k := by
  rw [mem_crisp_iff]
  constructor
  · rintro ⟨S, hS, heS⟩
    obtain ⟨u, hu, v, hv, huv, hsep⟩ := (crosses_iff e S).1 (Finset.mem_filter.1 heS).2
    exact ⟨u, hu, v, hv, huv, (lam_lt_iff E huv k).2 ⟨S, hsep, hS⟩⟩
  · rintro ⟨u, hu, v, hv, huv, hlam⟩
    obtain ⟨S, hsep, hS⟩ := (lam_lt_iff E huv k).1 hlam
    exact ⟨S, hS, Finset.mem_filter.2 ⟨he, (crosses_iff e S).2 ⟨u, hu, v, hv, huv, hsep⟩⟩⟩

theorem lt_iff_of_min_eq {a b k : ℕ} (h : min a k = min b k) : a < k ↔ b < k := by
  constructor <;> intro h' <;> omega

theorem lamW_lt_iff_lam {n : ℕ} (E : Finset (Finset (Fin n))) (k : ℕ)
    (H : List (Finset (Fin n) × ℕ)) (hH : ∀ S : Finset (Fin n), min (cut E S) k = min (cutW H S) k)
    {u v : Fin n} (huv : u ≠ v) : lamW H u v < k ↔ lam E u v < k := by
  rw [lamW_lt_iff H huv, lam_lt_iff E huv]
  exact exists_congr fun S => and_congr Iff.rfl (lt_iff_of_min_eq (hH S)).symm

end HypRecov.FC72

open HypRecov.FC72 in
theorem solution {n : ℕ} (E : Finset (Finset (Fin n))) (k : ℕ) :
    (∀ e ∈ E, 2 ≤ e.card →
      (e ∈ crisp E k ↔ ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ lam E u v < k)) ∧
    ∀ H : List (Finset (Fin n) × ℕ), (∀ S : Finset (Fin n), min (cut E S) k = min (cutW H S) k) →
      ∀ e ∈ E, 2 ≤ e.card →
        (e ∈ crisp E k ↔ ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ lamW H u v < k) := by
  refine ⟨fun e he _ => mem_crisp_iff_lam E k e he, fun H hH e he _ => ?_⟩
  rw [mem_crisp_iff_lam E k e he]
  refine exists_congr fun u => and_congr Iff.rfl (exists_congr fun v => and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨huv, h⟩; exact ⟨huv, (lamW_lt_iff_lam E k H hH huv).2 h⟩
  · rintro ⟨huv, h⟩; exact ⟨huv, (lamW_lt_iff_lam E k H hH huv).1 h⟩
