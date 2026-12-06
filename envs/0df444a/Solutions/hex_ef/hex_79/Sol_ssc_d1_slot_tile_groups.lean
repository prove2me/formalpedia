-- Prove2me | solution 1 for ssc_d1_slot_tile_groups
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:20.842823+00:00
-- url     : https://prove2.me/submissions/b4793845-3c5a-4ccc-9882-7611c12101f3

import Definitions.hex_79.hex_68.Def_SscTiles


theorem solution {K : Type} {n a r : ℕ} (place : Fin n → K × Fin (2^a)) (symbols : K → Fin r × Fin r)
    (i : Fin a) (e : Fin n) :
    let t := Ssc.D1.tileAt place i.val e
    let s := symbols (place e).1
    let groups := Ssc.D1.tileGroups symbols t
    (Ssc.D1.slotDigits (place e).2 i = (place e).2.val.testBit i.val) ∧
    groups = (if Ssc.D1.slotDigits (place e).2 i then (max s.1 s.2,min s.1 s.2)
      else (min s.1 s.2,max s.1 s.2)) ∧
    ∀ tile : Ssc.D1.Tile K i.val, (place e).1=tile.1 → groups.1 ≠ (Ssc.D1.tileGroups symbols tile).2 →
      (place e).2.val.testBit i.val=tile.2.val.testBit i.val ∧ groups.1=(Ssc.D1.tileGroups symbols tile).1 := by
  dsimp only
  have bit : Ssc.D1.slotDigits (place e).2 i = (place e).2.val.testBit i.val := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    change ((⟨(place e).2.val/2^i.val%2,Nat.mod_lt _ (by decide)⟩ : Fin 2)==1) = decide ((place e).2.val/2^i.val%2=1)
    by_cases h : (place e).2.val/2^i.val%2=1
    · simp [h]
    · have f : (⟨(place e).2.val/2^i.val%2,Nat.mod_lt _ (by decide)⟩ : Fin 2)≠1 :=
        fun eq => h (congrArg Fin.val eq)
      simp [f,h]
  refine ⟨bit,?_,?_⟩
  · simp [Ssc.D1.tileGroups,Ssc.D1.tileAt,bit,Nat.testBit_mod_two_pow]
  · intro tile key cross
    simp only [Ssc.D1.tileAt,Ssc.D1.tileGroups,Nat.testBit_mod_two_pow,Nat.lt_succ_self,
      decide_true,Bool.true_and] at cross ⊢
    rw [key] at cross ⊢
    cases hr : (place e).2.val.testBit i.val <;> cases hc : tile.2.val.testBit i.val <;> simp_all
