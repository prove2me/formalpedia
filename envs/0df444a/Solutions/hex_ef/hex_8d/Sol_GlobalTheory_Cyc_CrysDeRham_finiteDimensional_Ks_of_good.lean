-- Prove2me | solution 1 for GlobalTheory.Cyc.CrysDeRham.finiteDimensional_Ks_of_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:22:28.041976+00:00
-- url     : https://prove2.me/submissions/eb145d5f-d102-4d32-a4d2-fc14c2150000

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_1b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineCyclotomicLevelOfFinrankInvariants
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_36.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfRestrictGaloisDescentStatement
import Definitions.hex_31.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteDimensionalKsOfGood

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped TensorProduct
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.CrysDeRham
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.CrysDeRham
theorem _root_.solution {K LL : FinExt l} {s : ℕ} (h : Good K s LL) :
    FiniteDimensional ℚ_[l] ↥(Ks K s) := by
  have hle : Ks K s ≤ LL.1 := fun x hx => h.2.2.2 (Ks K s).val ⟨x, hx⟩
  have := LL.2
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion_injective hle)
end GlobalTheory.Cyc.CrysDeRham
