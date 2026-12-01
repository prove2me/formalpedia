-- Prove2me | solution 1 for GreedyUniformity.greedyScan_take_eq_inter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:52:03.329824+00:00
-- url     : https://prove2.me/submissions/62d67c11-eafc-4211-bc06-180e4131e0e4

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Theorems.hex_56.hex_e3.Thm_GreedyUniformity_precedes_mem_left
public import Theorems.hex_3d.hex_3c.Thm_GreedyUniformity_precedes_idxOf_lt
public import Theorems.hex_5b.hex_7f.Thm_GreedyUniformity_greedyScan_append

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace GreedyUniformity
theorem _root_.solution (l : List V) (I : Finset V)
    (hl : l.Nodup) (hI : IsIndependent G I)
    (hcert : ∀ ⦃w⦄, w ∉ I → ∃ u ∈ I, G.Adj u w ∧ Precedes l u w)
    (n : ℕ) :
    greedyScan G ∅ (l.take n) = I ∩ (l.take n).toFinset := by
  induction n with
  | zero =>
      simp [greedyScan]
  | succ n ih =>
      by_cases hn : n < l.length
      · let v : V := l[n]
        have htake :
            l.take (n + 1) = l.take n ++ [v] := by
          simpa [v] using (List.take_concat_get' l n hn).symm
        rw [htake, greedyScan_append]
        simp only [greedyScan]
        rw [ih]
        by_cases hv : v ∈ I
        · have hblock :
              ¬ ∃ u ∈ I ∩ (l.take n).toFinset, G.Adj u v := by
            rintro ⟨u, hu, hadj⟩
            have huI : u ∈ I := (Finset.mem_inter.mp hu).1
            exact (hI huI hv) hadj
          rw [greedyStep]
          simp only [hblock, if_false]
          ext x
          simp [htake, hv]
        · rcases hcert hv with ⟨u, huI, hadj, hprec⟩
          have hul : u ∈ l := precedes_mem_left hprec
          have hidx : l.idxOf u < l.idxOf v :=
            precedes_idxOf_lt hl hprec
          have hvidx : l.idxOf v = n := by
            simpa [v] using hl.idxOf_getElem n hn
          have hutake : u ∈ l.take n := by
            apply (List.mem_take_iff_idxOf_lt hul).2
            simpa [hvidx] using hidx
          have hblock :
              ∃ x ∈ I ∩ (l.take n).toFinset, G.Adj x v := by
            exact ⟨u, by simp [huI, hutake], hadj⟩
          rw [greedyStep]
          simp only [hblock, if_true]
          ext x
          simp [htake, hv]
      · have hle : l.length ≤ n := Nat.le_of_not_gt hn
        have htakeN : l.take n = l :=
          (List.take_eq_self_iff l).2 hle
        have htakeS : l.take (n + 1) = l :=
          (List.take_eq_self_iff l).2 (hle.trans (Nat.le_succ n))
        simpa [htakeN, htakeS] using ih
end GreedyUniformity
