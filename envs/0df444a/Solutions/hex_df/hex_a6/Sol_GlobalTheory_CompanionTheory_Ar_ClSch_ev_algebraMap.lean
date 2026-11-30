-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ClSch.ev_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:12:22.094141+00:00
-- url     : https://prove2.me/submissions/de11c24f-d5c4-42e9-b4fe-77daf9499d55

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClSch
open Polynomial HomogeneousLocalization
variable {Ω : Type} [Field Ω] {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}
namespace GlobalTheory.CompanionTheory.Ar.ClSch
theorem _root_.solution (r : o) : ev (algebraMap o (rees o x) r) = algebraMap o Ω r := by
  rw [ev_apply]
  change (algebraMap o (Polynomial Ω) r).eval 1 = _
  rw [Polynomial.algebraMap_apply, Polynomial.eval_C]
end GlobalTheory.CompanionTheory.Ar.ClSch
