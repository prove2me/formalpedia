-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Hodge.Nerve.DegZero.eval_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:51:48.649487+00:00
-- url     : https://prove2.me/submissions/e9fdfbc1-cf7d-4466-81d7-cd57b215323a

import Mathlib
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CubeResApply
import Definitions.hex_f1.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NerveCechDegreeZeroCompatible
import Theorems.hex_fd.hex_7f.Thm_GlobalTheory_CompanionTheory_Hodge_Nerve_DegZero_exists_pt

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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.CompanionTheory.Hodge.Nerve
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.Nerve GlobalTheory.CompanionTheory.Hodge.Nerve.DegZero
variable {R : Type} [CommRing R]
variable {C : Type} [Category.{0} C]
namespace GlobalTheory.CompanionTheory.Hodge.Nerve.DegZero
theorem _root_.solution (G : C ⥤ ModuleCat.{0} R) (x : NC G 0) (c : Fin (0 + 1) ⥤ C) :
    x c = x (pt (c.obj (Fin.last 0))) := by
  obtain ⟨a, rfl⟩ := exists_pt c
  rfl
end GlobalTheory.CompanionTheory.Hodge.Nerve.DegZero
