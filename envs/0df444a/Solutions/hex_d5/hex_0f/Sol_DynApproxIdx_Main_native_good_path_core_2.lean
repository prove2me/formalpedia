-- Prove2me | solution 2 for DynApproxIdx.Main.native_good_path_core
-- status  : ACCEPTED   (disprove)
-- author  : @jonas
-- created : 2026-12-14T14:30:13.887473+00:00
-- url     : https://prove2.me/submissions/fcb0432b-b88c-4d83-88ef-2e635b9102d7

import Definitions.hex_91.hex_44.Def_DynApproxIdx_Main_NativeGoodPathCore

open DynApproxIdx.Main

theorem solution : ¬ NativeGoodPathCore.Spec := by
  rintro ⟨c, _, e, h⟩
  obtain ⟨l, p, hl⟩ := h 1 one_pos
  obtain ⟨edit, query, K, d, _, _, _, _, _, run⟩ := hl 1 1 one_pos
  let L := Real.logb 2 2
  obtain ⟨q, hq⟩ := exists_nat_gt (K * 2 * (c^1 * L^1 / (Nat.factorial 1 : ℝ)) * L^e)
  let σ : List Op := [.ins 0 q]
  have allowed : RestrictedSeq 1 2 σ := by
    refine ⟨by simp [ValidSeq, ValidFrom, Op.Valid, σ], by decide, by simp [σ], ?_, ?_⟩
    · intro i hi
      simp [σ] at hi
      have : i = 0 := by omega
      exact ⟨0, q, by rw [this]; rfl⟩
    · intro i h₂ hi
      simp [σ] at hi
      omega
  obtain ⟨_, _, _, X, E, C, _, _, room, _⟩ := run 1 le_rfl 2 σ allowed _ le_rfl
  have large : q ≤ maxWord σ := by simp [σ, maxWord, Op.words]
  apply (not_le_of_gt hq)
  refine le_trans ?_ room
  exact_mod_cast (by omega : q ≤ 129+X+σ.length*E+2*(maxLen 1 σ+maxWord σ+1)+8+C)
