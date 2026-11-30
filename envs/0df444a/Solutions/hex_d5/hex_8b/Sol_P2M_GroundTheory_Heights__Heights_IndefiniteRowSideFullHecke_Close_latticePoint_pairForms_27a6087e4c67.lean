-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_latticePoint_pairForms_27a6087e4c67
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:33:07.19975+00:00
-- url     : https://prove2.me/submissions/87f5d555-c490-4edc-96a6-fed11ce9a5ed

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_a2.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_POneBlockStandard
import Definitions.hex_5a.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_LineDegreeBundleStatement
import Definitions.hex_ee.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_LatticePointPairForms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open NumberField Matrix TensorProduct ComplexAt
open scoped ComplexOrder
noncomputable section
variable {K : Type} [Field K] [NumberField K]
omit [NumberField K]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
theorem _root_.solution {R : Type*} [CommRing R] {d i N : ℕ} (om : Module.Basis (Fin d) ℤ (𝓞 K))
    (e : Fin d × Fin i ≃ Fin (N + 1)) (σ : K →+* R) (w : Fin i → R) :
    latticePoint (pairForms om e) σ w = fun _ t ↦ σ (om (e.symm t).1 : K) * w (e.symm t).2 := by
  funext _ t
  simp only [latticePoint, pairForms]
  rw [Finset.sum_eq_single (e.symm t).2 (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
