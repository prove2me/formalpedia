-- Prove2me | solution 2 for GlobalTheory.TorsLL.deg_Ks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:12:54.662963+00:00
-- url     : https://prove2.me/submissions/de87dc38-589b-48d5-bad9-fba64b023776

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_43.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSmulCocycleEqCoboundary
import Definitions.hex_74.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitOfEventually
import Definitions.hex_33.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorQuotientTorsionFreeComplete
import Definitions.hex_70.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordEquivariant
import Definitions.hex_f9.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationallyStatement
import Definitions.hex_25.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionExponentDevissageCommRing
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Definitions.hex_ad.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionBoundOfWeightHyp
import Theorems.hex_7d.hex_68.Thm_GlobalTheory_TorsLL_finrank_cyclotomicTowerBase_ne_zero
import Theorems.hex_71.hex_42.Thm_GlobalTheory_Cyc_finrank_Ks_and_chi_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
noncomputable section
open GlobalTheory GlobalTheory.TorsLL
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.TorsLL
theorem _root_.solution (K : FinExt l) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    Module.finrank ℚ_[l] ↥(Ks K j) = l ^ (j - i) * Module.finrank ℚ_[l] ↥(Ks K i) ∧
      Module.finrank ℚ_[l] ↥(Ks K i) ≠ 0 := by
  have hl : l.Prime := Fact.out
  have h1 := (finrank_Ks_and_chi_surjective l K).1
  rw [h1 j (hi.trans hij), h1 i hi]
  refine ⟨?_, mul_ne_zero (finrank_cyclotomicTowerBase_ne_zero K) (mul_ne_zero ?_ (pow_ne_zero _ hl.ne_zero))⟩
  · have : j - 1 = (j - i) + (i - 1) := by omega
    rw [this, pow_add]; ring
  · have := hl.two_le; omega
end GlobalTheory.TorsLL
