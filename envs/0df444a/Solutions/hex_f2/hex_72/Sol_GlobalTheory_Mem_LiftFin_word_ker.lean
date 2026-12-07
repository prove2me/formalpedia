-- Prove2me | solution 1 for GlobalTheory.Mem.LiftFin.word_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:06.970839+00:00
-- url     : https://prove2.me/submissions/81bd45e8-ee71-4752-bff7-e46b253d9104

import Mathlib
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_bf.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKernelLiftConvergesContinuousGrowthDerivStatement
import Definitions.hex_9b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GelfandOperatorAdjointDecayingStatement
import Definitions.hex_29.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmoothFunctionsOfClosedRightDerivativesStatement
import Definitions.hex_a5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelLiftGelfandInvariantFiniteOfFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum GlobalTheory.Mem.AutSpace GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CuspDecay GlobalTheory.Mem.Lift
open scoped TensorProduct ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftFin
variable {D : D7} {θ : InfF D} {V W : HSp D} {M : Type} [AddCommGroup M] [Module ℂ M]
  {κ : M →ₗ[ℂ] (GA D V → GA D W → ℂ)}
namespace GlobalTheory.Mem.LiftFin
theorem _root_.solution (hκ : IsKerSys θ V W κ) (l : List (D.what₂.Tau × Matrix (Fin V.rank) (Fin V.rank) ℂ))
    (hl : ∀ p ∈ l, p.2 ∈ lieAt V p.1) (f : M) : ∃ f', ∀ h, word θ V l (fun g => κ f g h) = fun g => κ f' g h := by
  induction l with
  | nil => exact ⟨f, fun _ => rfl⟩
  | cons p l ih =>
    obtain ⟨f', e⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    obtain ⟨f'', e'⟩ := hκ.derV p.1 p.2 (hl p List.mem_cons_self) f'
    refine ⟨f'', fun h => ?_⟩
    change Rder θ V p.1 p.2 (word θ V l fun g => κ f g h) = _
    rw [e h]
    funext g
    exact (e' g h).deriv
end GlobalTheory.Mem.LiftFin
