-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.NilChangeVar.theta_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:56:54.241825+00:00
-- url     : https://prove2.me/submissions/344825d5-de6f-4808-894f-237579abd1fe

import Mathlib
import Definitions.hex_0f.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotVanish
import Definitions.hex_f5.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfCommuteOfSeparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NilChangeVar
variable {n : ℕ}
local notation "cj" => (starRingEnd ℂ)
local notation "Mx" => Matrix (Fin n) (Fin n) ℂ
theorem solution (g : GL (Fin n) ℂ) :
    (thetaR cj n g).val = ((g⁻¹ : GL (Fin n) ℂ).val)ᴴ := by 
  rfl
