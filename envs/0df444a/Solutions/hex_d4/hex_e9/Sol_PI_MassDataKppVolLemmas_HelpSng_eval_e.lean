-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.HelpSng_eval_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:24:50.483127+00:00
-- url     : https://prove2.me/submissions/048f457f-b2f3-40ea-86c5-c91531c0888e

import Mathlib
import Definitions.hex_fd.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Single
import Definitions.hex_14.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_HelpSng
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets NumberField IsDedekindDomain
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst) (p : HeightOneSpectrum (𝓞 I.F))
private theorem tensMap_tmul_lemma_2 (v : HeightOneSpectrum (𝓞 I.F)) (a : Af I.F) (b : I.E) :
    tensMap (E := I.E) (evalV I.F v) (a ⊗ₜ[I.F] b) = evalV I.F v a ⊗ₜ[I.F] b := rfl
end PI.MassDataKppVolLemmas
end
end

set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets NumberField IsDedekindDomain
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst) (p : HeightOneSpectrum (𝓞 I.F))
namespace PI.MassDataKppVolLemmas
theorem _root_.solution : tensMap (E := I.E) (evalV I.F p) (eP I p) = 1 := by
  show tensMap (E := I.E) (evalV I.F p) (chi I p ⊗ₜ[I.F] (1 : I.E)) = 1
  rw [tensMap_tmul_lemma_2]
  show singleV I.F p 1 p ⊗ₜ[I.F] (1 : I.E) = 1
  rw [Comp_single_same, Algebra.TensorProduct.one_def]
end PI.MassDataKppVolLemmas
