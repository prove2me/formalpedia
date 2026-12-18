-- Prove2me | solution 1 for GlobalTheory.T.cartierDual_height_one_adjoin_primitive_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T00:12:45.363065+00:00
-- url     : https://prove2.me/submissions/2f12203b-1d1c-4050-8b4d-007d295e7754

import Mathlib
import Definitions.hex_7e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualHeightOneAdjoinPrimitiveEqTop
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_de.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualHeightOneAdjoinPrimitiveEqTopStatement
import Theorems.hex_db.hex_c8.Thm_GlobalTheory_HeightOneDual_adjoin_primitive_eq_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (K H : Type) [Field K] [CharP K p] [CommRing H] [HopfAlgebra K H] [IsCocomm K H] [Module.Finite K H], (∀ a ∈ augIdeal K H, a ^ p = 0) → Algebra.adjoin K {φ : CartierDual K H | cobOne K (CartierDual K H) φ = 0} = ⊤ := by
  first | exact @GlobalTheory.HeightOneDual.adjoin_primitive_eq_top | exact GlobalTheory.HeightOneDual.adjoin_primitive_eq_top | (intros; apply GlobalTheory.HeightOneDual.adjoin_primitive_eq_top <;> assumption)
end _root_.GlobalTheory.T
