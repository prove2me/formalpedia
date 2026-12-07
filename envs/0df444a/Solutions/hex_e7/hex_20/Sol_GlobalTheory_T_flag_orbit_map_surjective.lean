-- Prove2me | solution 1 for GlobalTheory.T.flag_orbit_map_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:44:16.352752+00:00
-- url     : https://prove2.me/submissions/4c57016a-11c1-4d54-8d3f-d12cf12154a0

import Mathlib
import Definitions.hex_49.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagOrbitMapSurjective
import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_fe.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagOrbitMapSurjectiveStatement
import Theorems.hex_7a.hex_18.Thm_GlobalTheory_FlagZ_surjective_orbit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι κ : Type) [Fintype ι] [Finite κ] (N : ℕ) (a : κ → ι) (l : κ → Fin (N + 1)), Function.Surjective (orbit a l) := by
  first | exact @GlobalTheory.FlagZ.surjective_orbit | exact GlobalTheory.FlagZ.surjective_orbit | (intros; apply GlobalTheory.FlagZ.surjective_orbit <;> assumption)
end _root_.GlobalTheory.T
