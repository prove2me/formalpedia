-- Prove2me | solution 1 for KSumFreeDilatesSharp.one_sided_k2_exact_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:22:25.968343+00:00
-- url     : https://prove2.me/submissions/c7167102-960f-4fbd-97cb-3a579093ec56

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP
import Theorems.hex_53.hex_3e.Thm_KSumFreeDilatesSharp_initWith_length
import Theorems.hex_e3.hex_3e.Thm_KSumFreeDilatesSharp_listNodup_append
import Theorems.hex_2f.hex_28.Thm_KSumFreeDilatesSharp_mem_append_iff
import Theorems.hex_f0.hex_f6.Thm_KSumFreeDilatesSharp_mem_revMapSub
import Theorems.hex_47.hex_d1.Thm_KSumFreeDilatesSharp_revMapSub_length
import Theorems.hex_ba.hex_7c.Thm_KSumFreeDilatesSharp_revMapSub_nodup
import Theorems.hex_b7.hex_bd.Thm_KSumFreeDilatesSharp_strictInc_all_le_last
import Theorems.hex_02.hex_a9.Thm_KSumFreeDilatesSharp_strictInc_init_all_lt_last
import Theorems.hex_a7.hex_ff.Thm_KSumFreeDilatesSharp_strictInc_init_nodup
import Theorems.hex_47.hex_ff.Thm_KSumFreeDilatesSharp_strictInc_nodup
import Theorems.hex_b4.hex_1c.Thm_KSumFreeDilatesSharp_strictInc_nodup_mem_gt

open KSumFreeDilatesSharp

theorem solution (xs : List Nat) (hinc : strictIncFrom 0 xs) :
    let A := 0 :: xs
    let s := lastWith 0 xs
    let W := xs ++ revMapSub (2 * s) (initWith 0 xs)
    listNodup W ∧
    W.length = 2 * A.length - 2 ∧
    (∀ w, w ∈ W → 0 < w ∧ ∃ a b, a ∈ A ∧ b ∈ A ∧ 2 * a = w + b) := by
  intro A s W
  have hnodup_xs : listNodup xs := strictInc_nodup 0 xs hinc
  have hnodup_init : listNodup (initWith 0 xs) := strictInc_init_nodup 0 xs hinc
  have hinit_lt_s : ∀ b, b ∈ initWith 0 xs → b < s := strictInc_init_all_lt_last 0 xs hinc
  have hnodup_rev : listNodup (revMapSub (2 * s) (initWith 0 xs)) :=
    revMapSub_nodup (2 * s) (initWith 0 xs) hnodup_init (fun b hb => by
      have := hinit_lt_s b hb; omega)
  have hdisj : ∀ x, x ∈ xs → ¬ (x ∈ revMapSub (2 * s) (initWith 0 xs)) := by
    intro x hx hmem
    have hxs : x ≤ s := strictInc_all_le_last 0 xs hinc x hx
    match (mem_revMapSub (2 * s) x (initWith 0 xs)).mp hmem with
    | ⟨b, hb, heq⟩ =>
      have hbs : b < s := hinit_lt_s b hb
      omega
  refine ⟨listNodup_append xs _ hnodup_xs hnodup_rev hdisj, ?_, ?_⟩
  · have hlen : W.length = xs.length + (revMapSub (2 * s) (initWith 0 xs)).length :=
      List.length_append
    rw [hlen, revMapSub_length, initWith_length]
    change xs.length + xs.length = 2 * (xs.length + 1) - 2
    omega
  · intro w hw
    have hinit_sub : ∀ (p : Nat) (ys : List Nat), ∀ b, b ∈ initWith p ys → b ∈ p :: ys := by
      intro p ys
      induction ys generalizing p with
      | nil => intro b hb; cases hb
      | cons y ys ih =>
        intro b hb
        cases hb with
        | head => exact List.Mem.head _
        | tail _ htl => exact List.Mem.tail _ (ih y b htl)
    have hlast_mem : ∀ (p : Nat) (ys : List Nat), lastWith p ys ∈ p :: ys := by
      intro p ys
      induction ys generalizing p with
      | nil => exact List.Mem.head _
      | cons y ys ih => exact List.Mem.tail _ (ih y)
    cases (mem_append_iff w xs (revMapSub (2 * s) (initWith 0 xs))).mp hw with
    | inl h1 =>
      have hpos : 0 < w := strictInc_nodup_mem_gt 0 xs hinc w h1
      exact ⟨hpos, w, w, List.Mem.tail _ h1, List.Mem.tail _ h1, by omega⟩
    | inr h2 =>
      match (mem_revMapSub (2 * s) w (initWith 0 xs)).mp h2 with
      | ⟨b, hb, heq⟩ =>
        have hbs : b < s := hinit_lt_s b hb
        have hpos : 0 < w := by omega
        exact ⟨hpos, s, b, hlast_mem 0 xs, hinit_sub 0 xs b hb, by omega⟩
