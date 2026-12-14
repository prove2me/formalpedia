-- Prove2me | solution 1 for BoundedPrimeGap.zhang_dhl_3500000_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-14T07:46:56.576171+00:00
-- url     : https://prove2.me/submissions/0fbe1e22-14fa-4147-b7f0-ec351f2d85fb
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Theorems.hex_11.hex_3a.Thm_gpy_exists_two_primes_of_secondMoment_gt
import Theorems.hex_23.hex_e2.Thm_BoundedPrimeGap_zhang_second_moment_gt

set_option maxRecDepth 10000


open Filter

open BoundedPrimeGap

/-- Zhang (Annals 179, 2014), Theorem 1, i.e. DHL[3500000, 2].

    The proof is built on the platform's Proved GPY library:
      * `zhang_second_moment_gt` (the single Open leaf) is the analytic core
        of the paper (Sections 3-14: GPY sieve main term + smooth-moduli
        distribution at level 1/2 + 1/584), giving a strict second-moment
        inequality;
      * `gpy_exists_two_primes_of_secondMoment_gt` (PLATFORM PROVED) converts
        that inequality into a translate containing two distinct primes;
      * the argument below then makes x unbounded to obtain infinitude. -/
theorem solution : DHL 3500000 2 := by
  intro h hh
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨X, hX⟩ := eventually_atTop.mp (zhang_second_moment_gt (h := h) hh)
  let x : ℕ := max X (N + 1)
  have hxX : X ≤ x := by dsimp [x]; omega
  have hxN : N < x := by dsimp [x]; omega
  obtain ⟨R, lam, hgt⟩ := hX x hxX
  obtain ⟨n, hnmem, i, j, hij, hpi, hpj⟩ :=
    gpy_exists_two_primes_of_secondMoment_gt h R lam hgt
  refine ⟨n, ?_, ?_⟩
  · -- membership: the translate contains at least two primes
    dsimp
    have hi : i ∈ Finset.univ.filter (fun k : Fin 3500000 => (n + h k).Prime) := by
      simp [hpi]
    have hj : j ∈ Finset.univ.filter (fun k : Fin 3500000 => (n + h k).Prime) := by
      simp [hpj]
    have hc : ({i, j} : Finset (Fin 3500000)) ⊆
        Finset.univ.filter (fun k : Fin 3500000 => (n + h k).Prime) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hi
      · exact hj
    have hc2 : ({i, j} : Finset (Fin 3500000)).card = 2 := by simp [hij]
    have hle := Finset.card_le_card hc
    omega
  · -- n exceeds N, since n > x > N
    exact lt_trans hxN (Finset.mem_Ioc.mp hnmem).1

