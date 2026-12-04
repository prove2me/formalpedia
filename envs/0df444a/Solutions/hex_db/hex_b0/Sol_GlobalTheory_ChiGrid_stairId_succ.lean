-- Prove2me | solution 1 for GlobalTheory.ChiGrid.stairId_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:55:38.3935+00:00
-- url     : https://prove2.me/submissions/448173f7-15fd-405a-ab4b-f7a4a8694648

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CmHostImaginaryGeneratorNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.ChiGrid
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.ChiGrid
theorem _root_.solution {𝔞 𝔞' : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E} (h : 𝔞' ≠ 0) {c : ℕ} (p q : Fin c)
    (hpq : q.1 = p.1 + 1) : stairId 𝔞 𝔞' c p = 𝔞 * 𝔞' * stairId 𝔞 𝔞' c q := by
  have h1 : c - p.1 = (c - q.1) + 1 := by have := q.2; omega
  unfold stairId
  rw [h1, hpq, pow_succ 𝔞' (p.1 + 1), pow_succ 𝔞]
  field_simp
end GlobalTheory.ChiGrid
