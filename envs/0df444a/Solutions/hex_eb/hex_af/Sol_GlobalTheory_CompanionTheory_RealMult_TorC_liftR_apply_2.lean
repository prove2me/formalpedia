-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RealMult.TorC.liftR_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:48:22.842907+00:00
-- url     : https://prove2.me/submissions/0073a863-3280-4807-bef6-1e1df321fbd2

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_1c.hex_c0.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_CreApply
import Definitions.hex_7b.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketWedgeFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealMult GlobalTheory.CompanionTheory.RealMult.TorC
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem solution {V' : Type} [AddCommGroup V'] [Module ℂ V'] (T : V →ₗ[ℂ] V') (x : Cr n V)
    (A : Finset (Ix n)) : liftR n T x A = T (x A) := by 
  rfl
