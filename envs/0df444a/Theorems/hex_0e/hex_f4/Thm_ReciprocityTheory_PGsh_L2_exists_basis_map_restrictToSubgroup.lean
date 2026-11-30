-- Prove2me | Theorems.hex_0e.hex_f4.Thm_ReciprocityTheory_PGsh_L2_exists_basis_map_restrictToSubgroup
-- name    : ReciprocityTheory.PGsh.L2.exists_basis_map_restrictToSubgroup
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T14:33:08.431797+00:00
-- url     : https://prove2.me/theorems/0ef44253-b868-4110-a50d-4644a57ed59c
-- title:
--   L2: exists basis map restrict To Subgroup
-- statement:
--   The L2 construction uses the exists basis map restrict To Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/MemSupOfRestrictToSubgroupMemSq.lean#L12-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/MemSupOfRestrictToSubgroupMemSq.lean#L12-L41

import Definitions.hex_92.hex_bd.Def_ReciprocityTheory_DualLattices_MemMapAugmentationIdealComapPullbackQuotient
import Definitions.hex_5a.hex_4a.Def_ReciprocityTheory_DualLattices_MemSupOfRestrictToSubgroupMemSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.L2
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {v : Valuation C NNReal}
variable {N : Type} [AddCommGroup N] [Fintype N] [DecidableEq N]

theorem ReciprocityTheory.PGsh.L2.exists_basis_map_restrictToSubgroup (hv : v.Integers R) (AA : HopfOrder (C := C) R N) (K : AddSubgroup N)
    [DecidablePred (· ∈ K)] :
    ∃ β : Matrix K K C, IsUnit β.det ∧
      AA.carrier.map (resK (R := R) K) = Submodule.span R (Set.range fun j k => β k j) := by sorry
