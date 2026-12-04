-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KFin.Adapted.herm_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:06:01.74551+00:00
-- url     : https://prove2.me/submissions/48a7c655-5305-4aec-9268-8a3123b73a43

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_3f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMaxEvenAdaptedLattice
import Theorems.hex_61.hex_c1.Thm_GlobalTheory_CompanionTheory_KFin_Adapted_herm_zero_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.Adapted
variable {R : Type} [CommRing R] {c : R →+* R} {𝔬 : Subring R}
  {V : Type} [AddCommGroup V] [Module R V] {h : V → V → R}
namespace GlobalTheory.CompanionTheory.KFin.Adapted
theorem _root_.solution (H : IsHerm c h) (x : V) : h 0 x = 0 := by
  rw [H.symm x 0, herm_zero_right H, map_zero]
end GlobalTheory.CompanionTheory.KFin.Adapted
