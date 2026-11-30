-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC.mem_spanOver_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:50:26.02213+00:00
-- url     : https://prove2.me/submissions/8da373df-8166-44c2-a268-264c9cabc77c

import Mathlib
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC
open GlobalTheory.CompanionTheory.Ar.Num
variable {o Ω : Type*} [CommRing o] [Field Ω] [Algebra o Ω] {E : Type*} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC
theorem _root_.solution (R : Subalgebra o Ω) {S : Set E} {e : E} (he : e ∈ S) :
    e ∈ spanOver R S :=
  AddSubgroup.subset_closure ⟨1, R.one_mem, e, he, (one_smul _ _).symm⟩
end GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC
