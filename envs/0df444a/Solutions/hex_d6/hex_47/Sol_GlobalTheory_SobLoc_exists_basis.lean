-- Prove2me | solution 1 for GlobalTheory.SobLoc.exists_basis
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:47:06.735913+00:00
-- url     : https://prove2.me/submissions/66a26004-eaa4-4888-8f0a-7763d29222a4

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_1d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyCompactSecondCountableT2
import Definitions.hex_e3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevIteratedOneParameterSubgroups
import Definitions.hex_19.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralLeOfExpandingStatement
import Definitions.hex_c2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeMulSetIntegralImage2OfForallLeStatement
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupSecondKindCoordinatesNearOneStatement
import Definitions.hex_ca.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevIteratedOneParameterSubgroupsWordsStatement
import Definitions.hex_d0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSobolevInequalityAdelicUnitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SobLoc
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem solution (Hm : ι → Mt n) : ∃ (N : ℕ) (τs : Fin N → ι) (Xs : Fin N → Mt n),
    (∀ i, Xs i ∈ lieH (Hm (τs i))) ∧ LinearIndependent ℝ (fun i => (Pi.single (τs i) (Xs i) : ι → Mt n)) ∧
    ∀ X : ι → Mt n, (∀ τ, X τ ∈ lieH (Hm τ)) →
      X ∈ Submodule.span ℝ (Set.range fun i => (Pi.single (τs i) (Xs i) : ι → Mt n)) := by
  obtain ⟨b, hb, hs, hl⟩ := exists_linearIndependent ℝ
    {Y : ι → Mt n | ∃ τ X, X ∈ lieH (Hm τ) ∧ Y = Pi.single τ X}
  have hf : b.Finite := hl.setFinite
  have : Fintype b := hf.fintype
  let e := (Fintype.equivFin b).symm
  choose τs Xs hX hY using fun i => hb (e i).2
  have he : (fun i => (Pi.single (τs i) (Xs i) : ι → Mt n)) = Subtype.val ∘ e := funext fun i => (hY i).symm
  refine ⟨_, τs, Xs, hX, ?_, fun X h => ?_⟩
  · rw [he]
    exact hl.comp _ e.injective
  · rw [he, Set.range_comp, e.surjective.range_eq, Set.image_univ, Subtype.range_coe, hs,
      ← Finset.univ_sum_single X]
    exact Submodule.sum_mem _ fun τ _ => Submodule.subset_span ⟨τ, X τ, h τ, rfl⟩
