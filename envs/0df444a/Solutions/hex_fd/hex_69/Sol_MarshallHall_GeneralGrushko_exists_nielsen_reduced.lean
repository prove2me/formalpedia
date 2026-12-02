-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.exists_nielsen_reduced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:22:37.44259+00:00
-- url     : https://prove2.me/submissions/9602e6c8-0a65-45f1-9acd-d11e69884188

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Theorems.hex_fb.hex_82.Thm_MarshallHall_GeneralGrushko_exists_nielsen_minimal
import Theorems.hex_9c.hex_b3.Thm_MarshallHall_GeneralGrushko_nielsenMinimal_nielsenReduced

set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {n : ℕ} (x : Fin n → G ∗ H) :
    ∃ y, NielsenEquivalent x y ∧ NielsenReduced y ∧
      tupleFactorLength y = nielsenMinLength x := by
  obtain ⟨y, hy, hmin, hlen⟩ := exists_nielsen_minimal x
  exact ⟨y, hy, nielsenMinimal_nielsenReduced hmin, hlen⟩
end MarshallHall.GeneralGrushko
