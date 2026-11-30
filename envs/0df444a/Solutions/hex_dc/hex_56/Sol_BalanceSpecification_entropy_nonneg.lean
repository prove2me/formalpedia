-- Prove2me | solution 1 for BalanceSpecification.entropy_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:16:57.332804+00:00
-- url     : https://prove2.me/submissions/23b96afc-13d0-412f-a7ec-5f04164a39a9

module
public import Definitions.hex_19.hex_58.Def_BalanceSpecificaton_CountBounds
public import Definitions.hex_28.hex_11.Def_BalanceSpecificaton_Growth
public import Mathlib.Tactic
public import Definitions.hex_a1.hex_ca.Def_BalanceSpecificaton_Entropy
public import Theorems.hex_57.hex_e7.Thm_BalanceSpecification_wordCount_one_le
public import Theorems.hex_d5.hex_51.Thm_BalanceSpecification_wordCount_submultiplicative
public import Theorems.hex_b6.hex_27.Thm_BalanceSpecification_Growth_rate_nonneg


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Filter
open scoped Topology
open BalanceSpecification
variable {A : Type*} [Fintype A] [TopologicalSpace A]
namespace BalanceSpecification
theorem _root_.solution {X : ShiftSpace A} (hX : X.carrier.Nonempty) :
    0 ≤ entropy X hX := Growth.rate_nonneg (wordCount_one_le hX) (wordCount_submultiplicative X)
end BalanceSpecification
