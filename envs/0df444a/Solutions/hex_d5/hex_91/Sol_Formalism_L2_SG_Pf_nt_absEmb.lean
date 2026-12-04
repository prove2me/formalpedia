-- Prove2me | solution 1 for Formalism.L2.SG.Pf.nt_absEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:17:54.735428+00:00
-- url     : https://prove2.me/submissions/4e743101-b1f3-470c-8921-4a86b76fe75d

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_64.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOp
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Theorems.hex_1f.hex_bb.Thm_Formalism_L2_SG_Pf_nt_mulStar
import Theorems.hex_af.hex_78.Thm_Formalism_L2_SG_Pf_nt_normSq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct
variable (I : AutInst)
namespace Formalism.L2.SG.Pf
theorem _root_.solution (σ : I.E →+* ℂ) : ∃ v : InfinitePlace I.F, ∀ a : I.E, ‖σ a‖ = ‖I.φ v a‖ := by
  set w := InfinitePlace.mk (σ.comp (algebraMap I.F I.E))
  refine ⟨w, fun a => ?_⟩
  obtain ⟨c, hc⟩ := nt_mulStar I a
  have h1 := nt_normSq I σ a
  have h2 := nt_normSq I (I.φ w) a
  rw [← hc] at h1 h2
  rw [I.φ_over] at h2
  have h3 : w.embedding c = σ (algebraMap I.F I.E c) := by
    rcases InfinitePlace.embedding_mk_eq (σ.comp (algebraMap I.F I.E)) with h | h
    · rw [h]; rfl
    · rw [h]
      show starRingEnd ℂ (σ (algebraMap I.F I.E c)) = σ (algebraMap I.F I.E c)
      rw [← h1, Complex.conj_ofReal]
  have h4 : Complex.normSq (σ a) = Complex.normSq (I.φ w a) := by
    exact_mod_cast h1.trans (h3.symm.trans h2.symm)
  have h5 : ‖σ a‖ ^ 2 = ‖I.φ w a‖ ^ 2 := by rw [Complex.sq_norm, Complex.sq_norm, h4]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h5
end Formalism.L2.SG.Pf
