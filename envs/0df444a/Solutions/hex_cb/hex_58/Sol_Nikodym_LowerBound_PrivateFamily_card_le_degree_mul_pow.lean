-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.card_le_degree_mul_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:00:52.670228+00:00
-- url     : https://prove2.me/submissions/5542a2ce-4106-42ac-bcd1-65d40a31ff7f

import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Definitions.hex_69.hex_24.Def_Nikodym_LowerBound_Counting_Points
import Theorems.hex_40.hex_f0.Thm_Nikodym_LowerBound_card_points_le
import Theorems.hex_c8.hex_12.Thm_Nikodym_LowerBound_PrivateFamily_lineIdeal_le_pointIdeal_b


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Filter Topology
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
open Nikodym.LowerBound.PrivateFamily
variable {E : Type*} [Fintype E] (P : PrivateFamily F d E)
namespace Nikodym.LowerBound.PrivateFamily
theorem _root_.solution (H : AlgebraInterface K d) {I : Ideal (MvPolynomial (Fin d) K)}
    (hI : I.IsPrime) (hIP : ∀ e, I ≤ P.lineIdeal (K := K) e) :
    Fintype.card E ≤ degree I * Fintype.card F ^ quotDim I := by
  classical
  refine le_trans ?_ (card_points_le (F := F) H hI)
  rw [← card_univ, ← card_image_of_injective univ P.b_injective]
  refine card_le_card fun x hx ↦ ?_
  obtain ⟨e, -, rfl⟩ := mem_image.mp hx
  exact mem_filter.mpr ⟨mem_univ _, (hIP e).trans (P.lineIdeal_le_pointIdeal_b e)⟩
end Nikodym.LowerBound.PrivateFamily
