-- Prove2me | solution 1 for GlobalTheory.FiltrationEquivalenceRelation.IsPr.hw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:15:03.780881+00:00
-- url     : https://prove2.me/submissions/ccddfa77-4c44-4954-8261-089524f486cb

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc
import Theorems.hex_3b.hex_a1.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiltrationEquivalenceRelation
open Formalism.BasicNotions.TH
open scoped InnerProductSpace
variable {p q : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {E : Ix p q → Ix p q → Module.End ℂ V}
namespace GlobalTheory.FiltrationEquivalenceRelation
namespace IsPr
theorem _root_.solution (h : Rep E) {π : Module.End ℂ V} {S : Submodule ℂ V} (hπ : IsPr π S) (hS : KSt E S)
    {ν : Ix p q → ℝ} {y : V} (hy : Hw E ν y) : Hw E ν (π y) :=
  ⟨fun a => by rw [← hπ.comm h hS (sb_refl a), hy.1, map_smul],
   fun a b hab => by rw [← hπ.comm h hS (posC_sb hab), hy.2 a b hab, map_zero]⟩
end IsPr
end GlobalTheory.FiltrationEquivalenceRelation
