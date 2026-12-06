-- Prove2me | solution 1 for GlobalTheory.MtIn.OpenLev.exists_nat_mem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T02:03:06.009995+00:00
-- url     : https://prove2.me/submissions/3073df26-3fe3-416e-97ac-25bc1f7b54ec

import Mathlib
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_4d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdMaximalCompactReductionPropertiesStatement
import Definitions.hex_d7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesStdMatched
import Definitions.hex_f3.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdFrameLevelSubgroupBoundedOpenHyperspecial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MtIn GlobalTheory.MtIn.OpenLev
open Classical
variable {D : D7} {n : ℕ}

theorem solution (T : Finset (Pl D.host.E)) :
    ∃ N : ℕ, 0 < N ∧ ∀ PP ∈ T, ((N : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal := by
  classical
  refine ⟨∏ PP ∈ T, Ideal.absNorm PP.asIdeal, ?_, ?_⟩
  · refine Finset.prod_pos fun PP _ => Nat.pos_of_ne_zero ?_
    exact mt Ideal.absNorm_eq_zero_iff.mp PP.ne_bot
  · intro PP hPP
    have hmem : ((Ideal.absNorm PP.asIdeal : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal := Ideal.absNorm_mem PP.asIdeal
    have hdvd : Ideal.absNorm PP.asIdeal ∣ ∏ Q ∈ T, Ideal.absNorm Q.asIdeal :=
      Finset.dvd_prod_of_mem _ hPP
    rcases hdvd with ⟨k, hk⟩
    rw [hk, Nat.cast_mul]
    exact PP.asIdeal.mul_mem_right _ hmem
