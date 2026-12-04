-- Prove2me | solution 1 for GlobalTheory.StepLaw.TypeDatum.mem_twoBlockTriangular_of_blockTriangular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:53:51.303124+00:00
-- url     : https://prove2.me/submissions/9c0c0da5-1b02-46a7-816e-f48c5d05cc14

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_4d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlacesLocalDatumBlockTriangularLaw
import Theorems.hex_f1.hex_34.Thm_GlobalTheory_StepLaw_TypeDatum_blkOf_le
import Theorems.hex_3a.hex_cd.Thm_GlobalTheory_StepLaw_TypeDatum_blkOf_eq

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
open GlobalTheory GlobalTheory.StepLaw GlobalTheory.StepLaw.TypeDatum
variable {κ : Type} [CommRing κ] {a b r t j : ℕ}
namespace GlobalTheory.StepLaw.TypeDatum
theorem _root_.solution (ea : a = r + j * t) (eb : b = r + (j + 1) * t) {g : GL (Fin b) κ}
    (hg : g ∈ blockTri (blkOf r t)) : g ∈ blockTri (blk2 a) := by
  intro p q hpq
  refine hg ?_
  unfold blk2 at hpq
  have hq : q.val < a := by
    by_contra hq
    split_ifs at hpq <;> omega
  have hp : a ≤ p.val := by
    by_contra hp
    split_ifs at hpq <;> omega
  rw [blkOf_eq ea eb p hp]
  exact Nat.lt_succ_of_le (blkOf_le ea q hq)
end GlobalTheory.StepLaw.TypeDatum
