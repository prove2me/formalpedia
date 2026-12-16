-- Prove2me | solution 1 for GlobalTheory.ThK.CtInt.integrableOn_of_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:57:14.696501+00:00
-- url     : https://prove2.me/submissions/e818fc09-134f-4810-86d0-e922dc490693

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_61.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedPlaneThetaIntegralStatement
import Definitions.hex_63.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariantStatement
import Definitions.hex_9b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataThetaIntegralContinuousStatement
import Definitions.hex_94.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCompactFundamentalSetStatement
import Definitions.hex_ed.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentHaarFundamentalDomainExists
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_51.hex_17.Thm_GlobalTheory_FunObj_SquareTriple_of_forall


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.CtInt
attribute [local instance] GlobalTheory.ThK.CtInt.topRingAE'
namespace GlobalTheory.ThK.CtInt
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {S : Subgroup (UA σ J)} {Γ : Subgroup S}
    {f : S → ℂ} (hf : Continuous f) (hinv : ∀ γ ∈ Γ, ∀ u, f (γ * u) = f u)
    {K : Set S} (hK : IsCompact K) (hcov : ∀ u : S, ∃ γ ∈ Γ, γ * u ∈ K)
    (μ : Measure S) {s : Set S} (hs : μ s ≠ ⊤) : IntegrableOn f s μ := by
  haveI : BorelSpace (UA σ J) := ⟨rfl⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine Measure.integrableOn_of_bounded (M := C) hs hf.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun u => ?_
  obtain ⟨γ, hγ, hγu⟩ := hcov u
  rw [← hinv γ hγ u]
  exact hC _ hγu
end GlobalTheory.ThK.CtInt
