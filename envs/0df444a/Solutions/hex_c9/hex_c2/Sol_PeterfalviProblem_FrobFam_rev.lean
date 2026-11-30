-- Prove2me | solution 1 for PeterfalviProblem.FrobFam.rev
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:50:06.738977+00:00
-- url     : https://prove2.me/submissions/8f216b6d-98c8-488b-8f7e-61e3dd11250f

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
import Theorems.hex_9b.hex_6d.Thm_PeterfalviProblem_SkewPair_rev

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open PeterfalviProblem.FrobFam
variable {data : Witness p q G} {e : ℕ}
namespace PeterfalviProblem.FrobFam
theorem _root_.solution (hp : p = 3) {A B X Y : GaloisField p q} (h : FrobFam data e A B X Y) :
    FrobFam data e B A (-X) (-Y) := by
  subst hp
  intro j
  have hodd : Odd (3 ^ j : ℕ) := (by decide : Odd (3 : ℕ)).pow
  have hrev := (h j).rev
  rwa [← hodd.neg_pow X, ← hodd.neg_pow Y] at hrev
end PeterfalviProblem.FrobFam
