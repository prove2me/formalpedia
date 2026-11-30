-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.form_update_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:57:24.484941+00:00
-- url     : https://prove2.me/submissions/bb304e37-356d-4bc4-aa8c-2fbf1f64aae4

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_96.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExceptionalIdealLeSpanPosDegree
import Definitions.hex_83.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativeFormsMapMemSpan
import Theorems.hex_8c.hex_9e.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_D_update

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
variable {K : Type} [Field K] {n d : ℕ}
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
theorem _root_.solution {a : ℕ} (y₀ : A) (x : Fin a → A) (i : Fin a) (u v : A) :
    form K y₀ (Function.update x i (u + v)) =
      form K y₀ (Function.update x i u) + form K y₀ (Function.update x i v) := by
  unfold form
  rw [D_update, D_update, D_update, map_add, AlternatingMap.map_update_add, smul_add]
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
