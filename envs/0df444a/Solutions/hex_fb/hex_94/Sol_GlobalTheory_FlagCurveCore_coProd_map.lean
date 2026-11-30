-- Prove2me | solution 1 for GlobalTheory.FlagCurveCore.coProd_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:12:00.161827+00:00
-- url     : https://prove2.me/submissions/9cba2728-8eec-4034-9fbf-bd96c7135ffb

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_1e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve GlobalTheory.FlagFormDeg Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagCurveCore
variable {σ β : Type} [DecidableEq σ] [DecidableEq β]
namespace GlobalTheory.FlagCurveCore
theorem _root_.solution {E E' R : Type} [DecidableEq E] [DecidableEq E'] [CommRing R] (A : Finset E) (g : E ↪ E')
    (f : E' → R) : coProd (A.map g) f = coProd A fun a => f (g a) := by
  rw [coProd, Finset.sum_map, coProd]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.map_erase, Finset.prod_map]
end GlobalTheory.FlagCurveCore
