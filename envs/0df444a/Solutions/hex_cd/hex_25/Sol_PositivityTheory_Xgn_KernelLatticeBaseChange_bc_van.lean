-- Prove2me | solution 1 for PositivityTheory.Xgn.KernelLatticeBaseChange.bc_van
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:34:15.358007+00:00
-- url     : https://prove2.me/submissions/bdb872e6-b5be-4493-9d71-c4f8f40779c3

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_57.hex_ec.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelLatticeBaseChange
import Theorems.hex_a9.hex_18.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_bc_apply
import Theorems.hex_5a.hex_13.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_mem_van

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.KernelLatticeBaseChange
variable {Ω C : Type} [Field Ω] [Field C] [Algebra Ω C]
variable {F : Type} [Zero F] {n : ℕ}
namespace PositivityTheory.Xgn.KernelLatticeBaseChange
theorem _root_.solution {i : ℕ} {g : (Fin n → F) → Ω} (hg : g ∈ vanSub Ω F n i) :
    bcMap Ω C _ g ∈ vanSub C F n i :=
  mem_van.2 fun x hx => by rw [bc_apply, mem_van.1 hg x hx, map_zero]
end PositivityTheory.Xgn.KernelLatticeBaseChange
