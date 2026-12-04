-- Prove2me | solution 1 for GlobalTheory.CobEdges.kill_eq_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:44:59.799574+00:00
-- url     : https://prove2.me/submissions/34e3063c-72bf-4007-8744-a4b96d470ba1

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_22.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal
import Theorems.hex_4d.hex_03.Thm_GlobalTheory_CobEdges_kill_subst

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
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.CobEdges
variable {R : Type} [CommRing R]
namespace GlobalTheory.CobEdges
theorem _root_.solution {σ τ : Type} [Finite τ] (e : σ ↪ τ) (F : MvPowerSeries τ R) :
    killCompl e F = subst (fun t => (killCompl e (X t) : MvPowerSeries σ R)) F := by
  have h := kill_subst e (a := fun t => (X t : MvPowerSeries τ R)) (fun t => constantCoeff_X t) F
  rw [subst_self] at h
  exact h
end GlobalTheory.CobEdges
