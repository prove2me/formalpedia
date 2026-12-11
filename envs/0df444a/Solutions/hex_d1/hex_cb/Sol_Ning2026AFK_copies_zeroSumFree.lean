-- Prove2me | solution 1 for Ning2026AFK.copies_zeroSumFree
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T00:47:51.827985+00:00
-- url     : https://prove2.me/submissions/094568bb-826f-453e-9152-5c62ba61dcfb

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
import Mathlib

set_option autoImplicit false

namespace Ning2026AFK

theorem copies_zeroSumFree {ι A : Type*} [AddCommGroup A] (s : ι → A) (hs : ZeroSumFree s)
    (t : ℕ) : ZeroSumFree (fun p : Fin t × ι => (Pi.single p.1 (s p.2) : Fin t → A)) := by
  classical
  intro T hTne hsum
  obtain ⟨p, hpT⟩ := hTne
  -- For each coordinate c, the c-th component of the sum is ∑ over block c
  have hcoord : ∀ c : Fin t,
      ∑ q ∈ T.filter (fun q : Fin t × ι => q.1 = c), s q.2 = 0 := by
    intro c
    have h := congrFun hsum c
    simp only [Pi.zero_apply] at h
    rw [Finset.sum_apply] at h
    -- sum over T of single = sum over filter
    rw [← h]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : q.1 = c
    · simp [Pi.single_apply, hq]
    · simp [Pi.single_apply, hq]
  -- pick block containing p
  set c := p.1
  set Tc := T.filter (fun q : Fin t × ι => q.1 = c)
  have hpTc : p ∈ Tc := Finset.mem_filter.mpr ⟨hpT, rfl⟩
  have hTcne : (Tc.image Prod.snd).Nonempty := ⟨p.2, Finset.mem_image.mpr ⟨p, hpTc, rfl⟩⟩
  -- sum over Tc.image snd of s = sum over Tc of s (snd injective on Tc since fst constant)
  have hinj : Set.InjOn Prod.snd (Tc : Set (Fin t × ι)) := by
    intro q1 hq1 q2 hq2 heq
    have h1 : q1.1 = c := (Finset.mem_filter.mp (Finset.mem_coe.mp hq1)).2
    have h2 : q2.1 = c := (Finset.mem_filter.mp (Finset.mem_coe.mp hq2)).2
    cases q1 with | mk a1 b1 =>
    cases q2 with | mk a2 b2 =>
    simp only [] at h1 h2 heq
    simp only [Prod.mk.injEq]
    exact ⟨h1.trans h2.symm, heq⟩
  have hsum_image : ∑ i ∈ Tc.image Prod.snd, s i = ∑ q ∈ Tc, s q.2 := by
    rw [Finset.sum_image]
    intro q1 hq1 q2 hq2 heq
    exact hinj (Finset.mem_coe.mpr hq1) (Finset.mem_coe.mpr hq2) heq
  exact hs (Tc.image Prod.snd) hTcne (by rw [hsum_image]; exact hcoord c)

end Ning2026AFK

theorem solution {ι A : Type*} [AddCommGroup A] (s : ι → A) (hs : Ning2026AFK.ZeroSumFree s)
    (t : ℕ) : Ning2026AFK.ZeroSumFree (fun p : Fin t × ι => (Pi.single p.1 (s p.2) : Fin t → A)) :=
  Ning2026AFK.copies_zeroSumFree s hs t
