-- Prove2me | solution 1 for GlobalTheory.TopInv.qOf_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:29:24.157452+00:00
-- url     : https://prove2.me/submissions/2268910c-a1b5-4fe9-8458-84c888a0b810

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.TopInv
open Formalism.L2.Col.LocE Formalism.L2.Col.Loc
variable {E K : Type} [Field E] [NumberField E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace GlobalTheory.TopInv
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) : ((qOf P : ℕ) : E) ≠ 0 := by
  rw [Nat.cast_ne_zero]
  exact fun h => P.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
end GlobalTheory.TopInv
