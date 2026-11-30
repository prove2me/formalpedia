-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.HelpSng_eval_e_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:51:38.29299+00:00
-- url     : https://prove2.me/submissions/efec77b3-e025-4484-ae44-c5e7f7db4661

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
theorem _root_.solution (v : HeightOneSpectrum (𝓞 I.F)) (hv : v ≠ p) :
    tensMap (E := I.E) (evalV I.F v) (eP I p) = 0 := by
  show tensMap (E := I.E) (evalV I.F v) (chi I p ⊗ₜ[I.F] (1 : I.E)) = 0
  rw [tensMap_tmul_lemma_2]
  show singleV I.F p 1 v ⊗ₜ[I.F] (1 : I.E) = 0
  rw [Comp_single_ne I p v hv, TensorProduct.zero_tmul]
end PI.MassDataKppVolLemmas
