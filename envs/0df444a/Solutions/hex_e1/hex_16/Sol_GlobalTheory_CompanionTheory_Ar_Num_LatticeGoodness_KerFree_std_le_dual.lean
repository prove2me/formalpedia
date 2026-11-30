-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerFree.std_le_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:17:17.064486+00:00
-- url     : https://prove2.me/submissions/a770895d-1c12-4aef-ba84-041a50d6a531

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_5a.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocFreeMapMkQIff
import Definitions.hex_6f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChangeStatement
import Definitions.hex_cb.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeSummandCriterionStatement
import Definitions.hex_76.hex_55.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumMemLoc
import Definitions.hex_0e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_Imports
import Definitions.hex_f1.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterLatticeKernelLocallyFree
import Theorems.hex_5f.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_KerFree_mem_dotDual_iff
import Theorems.hex_d6.hex_16.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_mem_stdLat
import Theorems.hex_46.hex_be.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_mem_stdLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerFree
open GlobalTheory.CompanionTheory.Ar.Num
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
namespace GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerFree
theorem _root_.solution (R : Subalgebra o Ω) {m : ℕ} {A : AddSubgroup (Fin m → Ω)}
    (h : A ≤ stdLat R (Fin m)) : stdLat R (Fin m) ≤ dotDual R A := by
  intro v hv
  rw [mem_dotDual_iff]
  intro l hl
  have hl' := (LatticeGoodness.mem_stdLat R).1 (h hl)
  have hv' := (LatticeGoodness.mem_stdLat R).1 hv
  show ∑ i, l i * v i ∈ R
  exact sum_mem fun i _ => R.mul_mem (hl' i) (hv' i)
end GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerFree
