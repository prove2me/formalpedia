-- Prove2me | solution 1 for GlobalTheory.CharFlag.stab_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:24:23.941518+00:00
-- url     : https://prove2.me/submissions/bb42eeb4-ea4d-4253-bef5-b83862716ad3

import Mathlib
import Definitions.hex_aa.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubRepApply
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
import Definitions.hex_1b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsSemisimplificationOf
import Definitions.hex_7a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyEqOfSemisimplification
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStableCharacterFlagOfCharpolyFactor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CharFlag
variable {k Γ V : Type} [Field k] [Group Γ] [AddCommGroup V] [Module k V]
namespace GlobalTheory.CharFlag
theorem _root_.solution (π : Representation k Γ V) (x : V) (c : Γ → k) (hx : ∀ g, π g x = c g • x) :
    Stab π (Submodule.span k {x}) := by
  intro g y hy
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  rw [map_smul, hx]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x))
end GlobalTheory.CharFlag
