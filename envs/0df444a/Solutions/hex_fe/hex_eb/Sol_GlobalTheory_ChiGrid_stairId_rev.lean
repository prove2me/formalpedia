-- Prove2me | solution 1 for GlobalTheory.ChiGrid.stairId_rev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:07:17.901474+00:00
-- url     : https://prove2.me/submissions/337ef358-c3b4-492d-8e13-dd23f2576211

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
theorem _root_.solution (𝔞 𝔞' : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) {c : ℕ} (p : Fin c) :
    stairId 𝔞' 𝔞 c p.rev = (stairId 𝔞 𝔞' c p)⁻¹ := by
  have h1 : c - p.rev.1 = p.1 + 1 := by have := p.2; rw [Fin.val_rev]; omega
  have h2 : p.rev.1 + 1 = c - p.1 := by have := p.2; rw [Fin.val_rev]; omega
  unfold stairId
  rw [h1, h2, mul_inv, inv_inv, mul_comm]
end GlobalTheory.ChiGrid
