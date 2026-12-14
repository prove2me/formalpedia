-- Prove2me | solution 1 for DynApproxIdx.Main.IndexGeometry.text_length_le_three_scale
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T23:35:47.115745+00:00
-- url     : https://prove2.me/submissions/382ce720-4f2a-41f6-99ca-ab6a10da3be1

import Definitions.hex_a4.hex_58.Def_DynApproxIdx_Main_RestrictedIndex
import Definitions.hex_8c.hex_46.Def_DynApproxIdx_Main_Index

open DynApproxIdx.Main

lemma op_apply_length_le (o : Op) (T : List ℕ) : (o.apply T).length ≤ T.length + 1 := by
  cases o with
  | ins p x =>
      have hlength : (T.take p).length + (T.drop p).length = T.length := by
        rw [← List.length_append, List.take_append_drop]
      simp only [Op.apply, List.length_append, List.length_cons]
      omega
  | del p => exact (List.length_eraseIdx_le T p).trans (Nat.le_add_right _ _)
  | qry κ P => simp [Op.apply]

lemma apply_textAt_succ_local {σ : List Op} {i : ℕ} {o : Op} (hop : σ[i]? = some o) :
    o.apply (textAt σ i) = textAt σ (i + 1) := by
  rw [textAt, textAt, List.take_add_one, hop]
  simp

lemma textAt_length_le_index (σ : List Op) (i : ℕ) : (textAt σ i).length ≤ i := by
  induction i with
  | zero => simp [textAt]
  | succ i ih =>
      by_cases hi : i < σ.length
      · have hop : σ[i]? = some σ[i] := List.getElem?_eq_getElem hi
        have hnext := apply_textAt_succ_local hop
        rw [← hnext]
        exact (op_apply_length_le _ _).trans (by omega)
      · have hlen : σ.length ≤ i := Nat.le_of_not_gt hi
        have htake : σ.take (i + 1) = σ.take i := by
          rw [List.take_of_length_le (hlen.trans (Nat.le_succ i)),
            List.take_of_length_le hlen]
        simpa only [textAt, htake] using ih.trans (Nat.le_succ i)

/-- Every text that a sequence of restricted operations passes through has length at most
`3 * s`: the sequence begins with `s` insertions, and beyond that point the restriction
`max(|T|, 2^k) ≤ 3s` applies. -/
theorem solution {k s : ℕ} {σ : List Op} (hσ : RestrictedSeq k s σ) (i : ℕ)
    (hi : i ≤ σ.length) : (textAt σ i).length ≤ 3 * s := by
  by_cases his : i < s
  · exact (textAt_length_le_index σ i).trans (by omega)
  · have hn := hσ.2.2.2.2 i (Nat.le_of_not_gt his) hi
    exact (Nat.le_max_left (textAt σ i).length (2 ^ k)).trans hn.2
