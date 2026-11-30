-- Prove2me | solution 1 for NUS.ForestPivotPlan.chosenRow_core_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:37:26.197356+00:00
-- url     : https://prove2.me/submissions/0db86571-ff63-4d11-be20-62d3860bd349

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression

set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.ForestPivotPlan
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {st : CompressionState S P C V} {R : ℤ}
namespace NUS.ForestPivotPlan
theorem _root_.solution (plan : ForestPivotPlan st R)
    {v : V} {y : Option V} (h : plan.parent v = some y) :
    (∑ c : C,
      |st.basis.repr (Submodule.Quotient.mk (plan.chosenRow h)) (Sum.inl c)|) ≤ R :=
  (plan.chosenRow_spec h).2.2.2
end NUS.ForestPivotPlan
