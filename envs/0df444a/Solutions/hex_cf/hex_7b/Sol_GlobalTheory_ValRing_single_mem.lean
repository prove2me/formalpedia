-- Prove2me | solution 1 for GlobalTheory.ValRing.single_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:49:32.968272+00:00
-- url     : https://prove2.me/submissions/59c3aa67-3e12-43a2-9929-73f033abca8a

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
theorem _root_.solution (ρ : Γ →* GL (Fin n) K) (S : Finset Γ) (h1 : (1 : Γ) ∈ S) (i : Fin n) :
    (Pi.single i 1 : Fin n → K) ∈ lat O ρ S :=
  Submodule.subset_span ⟨(⟨1, h1⟩, i), by
    show ((ρ 1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ (Pi.single i 1 : Fin n → K) = _
    rw [map_one, Units.val_one, Matrix.one_mulVec]⟩
end GlobalTheory.ValRing
