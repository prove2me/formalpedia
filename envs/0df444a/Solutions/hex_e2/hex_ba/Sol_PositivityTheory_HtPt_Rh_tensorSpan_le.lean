-- Prove2me | solution 1 for PositivityTheory.HtPt.Rh.tensorSpan_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:53:27.771252+00:00
-- url     : https://prove2.me/submissions/58a05d21-e3c9-4162-9269-b79399428752

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_57.hex_6a.Def_ReciprocityTheory_DualLattices_MemDualLat
import Definitions.hex_5a.hex_4a.Def_ReciprocityTheory_DualLattices_MemSupOfRestrictToSubgroupMemSq
import Definitions.hex_59.hex_f9.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_EqOfProdEq
import Definitions.hex_1b.hex_2d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TensorSpanLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rh
open scoped TensorProduct Kronecker
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {Q : Type} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
namespace PositivityTheory.HtPt.Rh
theorem _root_.solution (A : HopfOrder (C := C) R Q) {F : Q × Q → C} (hF : F ∈ tensorSpan R A.carrier) :
    (fun p : Q × Q => F (p.1, -p.2)) ∈ (ev A).range := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨g, hg, h, hh, rfl⟩ := hF
    exact ⟨(⟨g, hg⟩ : subalg A) ⊗ₜ (⟨_, A.antipode h hh⟩ : subalg A), rfl⟩
  | zero => exact Subalgebra.zero_mem _
  | add F G _ _ hF hG => exact Subalgebra.add_mem _ hF hG
  | smul c F _ hF => exact Subalgebra.smul_mem _ hF c
end PositivityTheory.HtPt.Rh
