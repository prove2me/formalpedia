-- Prove2me | solution 1 for IsingPottsLadderV4.os_null_basis_linear_independence_and_rank2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:45:38.651027+00:00
-- url     : https://prove2.me/submissions/35fe101d-68a5-4c17-8579-c590377efe38

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution
    (Wplus : Bool → Nat → Int) (M : Nat) (hM : 1 ≤ M)
    (hwF : Wplus false 0 ≠ 0) (hwT : Wplus true 0 ≠ 0) :
    (∀ (c : Bool → Nat → Int),
      (∀ s i, i < M →
        sumFin (fun k => if 1 ≤ k then c false k * osNullVec Wplus false k s i +
                                        c true k * osNullVec Wplus true k s i else 0) M = 0) →
      ∀ s k, 1 ≤ k → k < M → c s k = 0) ∧
    (osBoundaryProj Wplus (fun s i => if s = false ∧ i = 0 then 1 else 0) M false = Wplus false 0 ∧
     osBoundaryProj Wplus (fun s i => if s = false ∧ i = 0 then 1 else 0) M true = 0 ∧
     osBoundaryProj Wplus (fun s i => if s = true ∧ i = 0 then 1 else 0) M false = 0 ∧
     osBoundaryProj Wplus (fun s i => if s = true ∧ i = 0 then 1 else 0) M true = Wplus true 0) := by
  constructor
  · intro c hzero s0 k0 hk1 hk2
    have heval := hzero s0 k0 hk2
    have haux : ∀ m, m ≤ M →
        sumFin (fun k => if 1 ≤ k then c false k * osNullVec Wplus false k s0 k0 +
                                        c true k * osNullVec Wplus true k s0 k0 else 0) m =
        (if k0 < m then -(c s0 k0 * Wplus s0 0) else 0) := by
      intro m hm
      induction m with
      | zero => simp [sumFin]
      | succ m ih =>
        rw [sumFin, ih (by omega)]
        by_cases hmk : m = k0
        · subst hmk
          have h1 : ¬ (m < m) := by omega
          have h2 : m < m + 1 := by omega
          have hne0 : m ≠ 0 := by omega
          cases s0 <;> simp only [hk1, h1, h2, hne0, osNullVec, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;> grind
        · have hterm : (if 1 ≤ m then c false m * osNullVec Wplus false m s0 k0 +
                                       c true m * osNullVec Wplus true m s0 k0 else 0) = 0 := by
            have hk0ne : k0 ≠ 0 := by omega
            have hkne : k0 ≠ m := fun h => hmk h.symm
            by_cases hm1 : 1 ≤ m
            · cases s0 <;> simp [hm1, osNullVec, hk0ne, hkne]
            · simp [hm1]
          rw [hterm]
          by_cases hlt : k0 < m
          · have hlt' : k0 < m + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬ (k0 < m + 1) := by omega
            simp [hlt, hlt']
    rw [haux M (Nat.le_refl M)] at heval
    simp only [hk2, ↓reduceIte] at heval
    have hmul0 : c s0 k0 * Wplus s0 0 = 0 := by omega
    cases Int.mul_eq_zero.mp hmul0 with
    | inl hc => exact hc
    | inr hw => cases s0 <;> contradiction
  · have hloc : ∀ (sTarget s : Bool),
        osBoundaryProj Wplus (fun s' i => if s' = sTarget ∧ i = 0 then 1 else 0) M s =
        if s = sTarget then Wplus sTarget 0 else 0 := by
      intro sTarget s
      unfold osBoundaryProj
      have haux : ∀ m, m ≤ M →
          sumFin (fun i => (if s = sTarget ∧ i = 0 then 1 else 0) * Wplus s i) m =
          if 0 < m ∧ s = sTarget then Wplus sTarget 0 else 0 := by
        intro m hm
        induction m with
        | zero => simp [sumFin]
        | succ m ih =>
          rw [sumFin, ih (by omega)]
          by_cases hm0 : m = 0
          · subst hm0
            by_cases hs : s = sTarget
            · subst hs; simp
            · simp [hs]
          · have hlt0 : 0 < m := by omega
            have hlt0' : 0 < m + 1 := by omega
            by_cases hs : s = sTarget
            · subst hs; simp [hm0, hlt0, hlt0']
            · simp [hm0, hs]
      rw [haux M (Nat.le_refl M)]
      have h0M : 0 < M := by omega
      by_cases hs : s = sTarget <;> simp [h0M, hs]
    exact ⟨by simpa using hloc false false, by simpa using hloc false true,
           by simpa using hloc true false, by simpa using hloc true true⟩
