-- Prove2me | solution 1 for GlobalTheory.T.dual_lattice_degree_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:19:39.163754+00:00
-- url     : https://prove2.me/submissions/93956d0a-dc8d-4498-acf3-47dfb7cacb1b

import Mathlib
import Definitions.hex_50.hex_40.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualLatticeDegreeNeg
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_15.hex_77.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualLatticeDegreeNegStatement
import Theorems.hex_cb.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_Crv_DegDual_deg_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (C : ACurve K) (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (V' : Type) [AddCommGroup V'] [Module K V'] [FiniteDimensional K V'] (L : C.I → AddSubgroup V) (B : V →ₗ[K] V' →ₗ[K] K), IsBun C L → Function.Bijective B → IsBun C (dualLat C L B) ∧ deg C (dualLat C L B) = - deg C L ∧ dualLat C (dualLat C L B) B.flip = L := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Crv.DegDual.deg_dual | exact GlobalTheory.CompanionTheory.Ar.Crv.DegDual.deg_dual | (intros; apply GlobalTheory.CompanionTheory.Ar.Crv.DegDual.deg_dual <;> assumption)
end _root_.GlobalTheory.T
