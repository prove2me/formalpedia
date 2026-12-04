-- Prove2me | solution 1 for GlobalTheory.OmegaTwistLaw.lowZero_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:16:53.150247+00:00
-- url     : https://prove2.me/submissions/05ccc1a6-d213-4bcc-9cfa-ed740b438e63

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_f9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TwistPlacesLocalDatumBlockTriangularLaw
import Theorems.hex_90.hex_a7.Thm_Formalism_L2_DIV_mem_blockTri


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.OmegaTwistLaw
variable {κ : Type} [CommRing κ]
namespace GlobalTheory.OmegaTwistLaw
theorem _root_.solution {n r : ℕ} {g : GL (Fin n) κ} (h : g ∈ blockTri (blk2 r)) : LowZero r g.val := by
  intro i j hi hj
  refine mem_blockTri.mp h i j ?_
  have h1 : blk2 r i = 1 := if_neg (not_lt.mpr hi)
  have h0 : blk2 r j = 0 := if_pos hj
  rw [h0, h1]
  exact Nat.zero_lt_one
end GlobalTheory.OmegaTwistLaw
