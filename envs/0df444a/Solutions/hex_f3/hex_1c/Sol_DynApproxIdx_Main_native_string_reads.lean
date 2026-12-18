-- Prove2me | solution 1 for DynApproxIdx.Main.native_string_reads
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T08:53:10.107474+00:00
-- url     : https://prove2.me/submissions/d7463100-a253-4fcc-be79-7b2023c2e97c

import Definitions.hex_4e.hex_43.Def_DynApproxIdx_Main_NativeStringCalls
open DynApproxIdx.Main DynApproxIdx.Main.NativeStringCalls DynBrooks
open DynApproxIdx.Main.RangeTree.RAM (At)

private theorem cell_bound {w : ℕ} {x y : Config w}
    (h : ∀ k, k ≠ 22 → y.mem k = x.mem k) :
    usedCells y ≤ usedCells x + 1 := by
  apply le_trans _ (Set.encard_insert_le {k | x.mem k ≠ 0} 22)
  apply Set.encard_mono
  intro k hk
  by_cases he : k = 22
  · exact Or.inl he
  · exact Or.inr (by change x.mem k ≠ 0; rw [← h k he]; exact hk)

private theorem clipped_read (xs : List ℕ) (n : ℕ) :
    xs[clip xs n]?.getD 0 = xs[n]?.getD 0 := by
  unfold clip
  by_cases h : n ≤ xs.length
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega), List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

private theorem read_zero {w : ℕ} (P : Program) (η : ℕ → BitVec w) (c : Config w) :
    let y := run P η c 0
    y.pc = c.pc+0 ∧ y.input=c.input ∧ y.output=c.output ∧ y.coinPos=c.coinPos ∧
    (∀ k, k≠22 → y.mem k=c.mem k) ∧ usedCells y ≤ usedCells c+1 := by
  exact ⟨rfl,rfl,rfl,rfl,fun _ _ => rfl,cell_bound (fun _ _ => rfl)⟩

theorem solution : Letters := by
  intro w P η c Q corpus x d h xs mem
  constructor
  · intro fetch code
    have h0 : P[c.pc]? = some (.load 22 17) := code 0 (by decide)
    have h1 : run P η c 1 = c.assign 22 (c.mem (c.mem 17).toNat) := by
      change step P η c = _
      simp only [step,h0]
    refine ⟨?_,?_,?_⟩
    · rw [h1]
      simp only [StaticErrataOracleIndex.step,fetch,Config.assign,Function.update_self]
      exact mem.len
    · intro j hj hc
      have : j=0 := by omega
      subst j
      obtain ⟨i,hi⟩ := hc.1
      change P[c.pc]? = _ at hi
      rw [h0] at hi
      cases hi
    · intro j hj
      rcases Nat.eq_zero_or_pos j with hz|hp
      · subst j; exact read_zero P η c
      have : j=1 := by omega
      subst j
      rw [h1]
      have f : ∀ k, k ≠ 22 → (c.assign 22 (c.mem (c.mem 17).toNat)).mem k=c.mem k :=
        fun _ hk => Function.update_of_ne hk _ _
      exact ⟨rfl,rfl,rfl,rfl,f,cell_bound f⟩
  · intro i fetch code clipped
    have h0 : P[c.pc]? = some (.add 22 16 19) := code 0 (by decide)
    have h1 : P[c.pc+1]? = some (.load 22 22) := code 1 (by decide)
    let y := c.assign 22 (c.mem 16+c.mem 19)
    let z := y.assign 22 (y.mem (y.mem 22).toNat)
    have r1 : run P η c 1 = y := by
      change step P η c = _
      simp only [step,h0]; rfl
    have r2 : run P η c 2 = z := by
      change step P η (run P η c 1) = _
      rw [r1]
      have h' : P[y.pc]? = some (.load 22 22) := h1
      simp only [step,h']; rfl
    have f : ∀ k, k ≠ 22 → y.mem k=c.mem k := fun _ hk => Function.update_of_ne hk _ _
    have g : ∀ k, k ≠ 22 → z.mem k=c.mem k :=
      fun k hk => (Function.update_of_ne hk _ _).trans (f k hk)
    refine ⟨?_,?_,?_⟩
    · rw [r2]
      have eq : (y.mem 22).toNat = (c.mem 16).toNat + clip xs (x.mem i).toNat := by
        simp only [y,Config.assign,Function.update_self,BitVec.toNat_add,clipped]
        apply Nat.mod_eq_of_lt
        exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.min_le_right _ _) _) mem.fits
      have disjoint : (y.mem 22).toNat ≠ 22 := by
        rw [eq]
        have := mem.low
        omega
      have zz : z.mem 22 = y.mem (y.mem 22).toNat := by simp [z,Config.assign]
      rw [zz,f _ disjoint,eq,mem.data (clip xs (x.mem i).toNat) (Nat.min_le_right _ _),clipped_read]
      simp only [StaticErrataOracleIndex.step,fetch,Config.assign,Function.update_self]
      rfl
    · intro j hj hc
      obtain ⟨k,hk⟩ := hc.1
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
      · change P[c.pc]? = _ at hk
        rw [h0] at hk
        cases hk
      · rw [r1] at hk
        change P[c.pc+1]? = _ at hk
        rw [h1] at hk
        cases hk
    · intro j hj
      rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
      · exact read_zero P η c
      · rw [r1]; exact ⟨rfl,rfl,rfl,rfl,f,cell_bound f⟩
      · rw [r2]; exact ⟨rfl,rfl,rfl,rfl,g,cell_bound g⟩
