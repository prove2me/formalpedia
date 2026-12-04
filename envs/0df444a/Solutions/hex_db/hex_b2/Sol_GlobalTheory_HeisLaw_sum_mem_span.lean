-- Prove2me | solution 1 for GlobalTheory.HeisLaw.sum_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:27:37.644975+00:00
-- url     : https://prove2.me/submissions/da0f6829-21ad-4cfb-b69b-3a49792bdd5c

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_6c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NEqAndIsClosed
import Definitions.hex_51.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentActionCocycle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Per MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeisLaw
open GlobalTheory.BesselCompare GlobalTheory.RootExch GlobalTheory.BesselClosed
variable {D : D7} {L A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
variable (d : FJDat L A B ι)
namespace GlobalTheory.HeisLaw
theorem _root_.solution (b : Fin d.ρ → AE D) : ∑ l, b l • vecA B (d.e l) ∈ spanLt B d.e d.ρ :=
  ⟨b, fun l hl => absurd l.2 (by omega), rfl⟩
end GlobalTheory.HeisLaw
