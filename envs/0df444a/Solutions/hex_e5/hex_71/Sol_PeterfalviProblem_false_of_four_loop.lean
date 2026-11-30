-- Prove2me | solution 1 for PeterfalviProblem.false_of_four_loop
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:39:45.659503+00:00
-- url     : https://prove2.me/submissions/288c9094-c8da-4ab9-b85c-f97cd73fc2bb

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
import Theorems.hex_9b.hex_6d.Thm_PeterfalviProblem_SkewPair_rev
import Theorems.hex_b9.hex_0a.Thm_PeterfalviProblem_SkewPair_comp
import Theorems.hex_c9.hex_c2.Thm_PeterfalviProblem_FrobFam_rev
import Theorems.hex_05.hex_31.Thm_PeterfalviProblem_FrobFam_comp
import Theorems.hex_9a.hex_44.Thm_PeterfalviProblem_FrobFam_false_of_self

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (hp : p = 3)
    (hqprime : q.Prime) (hq3 : q ≠ 3) (hqodd : Odd q) {e : ℕ} (he : Odd e)
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {A B₁ B₂ B₃ X₁ Y₁ X₂ Y₂ X₃ Y₃ X₄ Y₄ : GaloisField p q}
    (h₁ : FrobFam data e A B₁ X₁ Y₁) (h₂ : FrobFam data e B₁ B₂ X₂ Y₂)
    (h₃ : FrobFam data e B₃ B₂ X₃ Y₃) (h₄ : FrobFam data e A B₃ X₄ Y₄)
    (hA0 : A ≠ 0)
    (hW : ¬(X₁ + X₂ - X₃ - X₄ = 0 ∧ Y₁ + Y₂ - Y₃ - Y₄ = 0)) : False := by
  subst hp
  have hcomp := ((h₁.comp h₂).comp (h₃.rev rfl)).comp (h₄.rev rfl)
  rw [show X₁ + X₂ + -X₃ + -X₄ = X₁ + X₂ - X₃ - X₄ by ring,
    show Y₁ + Y₂ + -Y₃ + -Y₄ = Y₁ + Y₂ - Y₃ - Y₄ by ring] at hcomp
  exact FrobFam.false_of_self data rfl hqprime hq3 hqodd he hcube hexp hA0 hW hcomp
end PeterfalviProblem
