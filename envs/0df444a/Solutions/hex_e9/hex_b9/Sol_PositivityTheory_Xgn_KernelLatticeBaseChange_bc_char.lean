-- Prove2me | solution 1 for PositivityTheory.Xgn.KernelLatticeBaseChange.bc_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:34:11.491176+00:00
-- url     : https://prove2.me/submissions/518ede91-f88e-4c83-9269-976d76e62750

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_57.hex_ec.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelLatticeBaseChange
import Theorems.hex_5a.hex_13.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_mem_van
import Theorems.hex_1f.hex_dc.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_mem_char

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
theorem _root_.solution {χ : F → Ω} {i : Fin n} {g : (Fin n → F) → Ω} (hg : g ∈ charSub χ i) :
    bcMap Ω C _ g ∈ charSub (fun a => algebraMap Ω C (χ a)) i := by
  obtain ⟨c, hc⟩ := mem_char.1 hg
  refine mem_char.2 ⟨algebraMap Ω C c, mem_van.2 fun x hx => ?_⟩
  have := congrArg (algebraMap Ω C) (mem_van.1 hc x hx)
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, map_zero] at this
  exact this
end PositivityTheory.Xgn.KernelLatticeBaseChange
