-- Prove2me | solution 1 for GlobalTheory.DRFil.exists_rep_of_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:53:56.274291+00:00
-- url     : https://prove2.me/submissions/1dcfa392-52eb-4b01-837e-0a0d27092496

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_fb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CLTateInvariantsFiniteExtensionMem
import Definitions.hex_9e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfTateTwistInvariantFiniteExtension
import Definitions.hex_07.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyThetaDeRhamFilZeroConcretePeriod
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_66.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamDieudonneSpansTensorDeRhamPeriodsStatement
import Definitions.hex_05.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComparisonIsFiltered

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.DRFil
variable {G B M : Type} [CommRing B] [AddCommGroup M] [Module B M]
  (σ : G → B →+* B) (ρ : G → M →+ M) (F : ℤ → AddSubgroup B) (FM : ℤ → AddSubgroup M)
namespace GlobalTheory.DRFil
theorem _root_.solution {a : ℤ} {y : M} (hy : y ∈ Submodule.span ℤ (gens ρ F FM a)) :
    ∃ (m : ℕ) (k : Fin m → ℤ) (b : Fin m → B) (d : Fin m → M),
      (∀ i, (∀ g, ρ g (d i) = d i) ∧ d i ∈ FM (k i) ∧ b i ∈ F (a - k i)) ∧ y = ∑ i, b i • d i := by
  obtain ⟨m, f, x, rfl⟩ := Submodule.mem_span_set'.1 hy
  choose k b d h1 h2 h3 h4 using fun i => (x i).2
  refine ⟨m, k, fun i => f i • b i, d, fun i => ⟨h1 i, h2 i, (F _).zsmul_mem (h3 i) _⟩, ?_⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h4, smul_assoc]
end GlobalTheory.DRFil
