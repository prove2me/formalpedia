-- Prove2me | solution 1 for GlobalTheory.ValRing.lat_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:20:58.997136+00:00
-- url     : https://prove2.me/submissions/542bf4bd-76a8-49d2-ab53-9196bf380bbe

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_1b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgClosedResidueField
import Definitions.hex_47.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ClosedBallValuationSubringToSubring
import Definitions.hex_d2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationRingModel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.ValRing
variable {K : Type} [Field K] (O : ValuationSubring K) {Γ : Type} [Group Γ] {n : ℕ}
namespace GlobalTheory.ValRing
theorem _root_.solution (ρ : Γ →* GL (Fin n) K) (S : Finset Γ) : Module.Finite O (lat O ρ S) :=
  Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
end GlobalTheory.ValRing
