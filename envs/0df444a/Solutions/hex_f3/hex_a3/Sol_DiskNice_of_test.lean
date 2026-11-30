-- Prove2me | solution 1 for DiskNice.of_test
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:12:45.473649+00:00
-- url     : https://prove2.me/submissions/1e0457ff-4ce1-4660-bf44-48b9a48e90d0

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_a2.hex_85.Thm_test_eq_zero_of_not_mem

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {q : ℂ → ℝ}
namespace DiskNice
theorem _root_.solution (hq : q ∈ testFunctions (ball (0 : ℂ) 1)) : DiskNice q :=
  ⟨univ, isOpen_univ, subset_univ _, (hq.1.of_le (by norm_cast)).contDiffOn,
    fun z hz => test_eq_zero_of_not_mem hq (by simp [mem_sphere_zero_iff_norm.1 hz])⟩
end DiskNice
