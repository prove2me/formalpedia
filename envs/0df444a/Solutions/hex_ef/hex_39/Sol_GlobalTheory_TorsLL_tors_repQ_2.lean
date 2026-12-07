-- Prove2me | solution 2 for GlobalTheory.TorsLL.tors_repQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:11:36.268828+00:00
-- url     : https://prove2.me/submissions/672cdc8a-8337-4b54-b8e3-61373092cda4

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
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_TorsLL_tors_repX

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
theorem _root_.solution {P : LocPrime l} (AI : LocAinf l P) (G H : Subgroup (GQ l))
    (hHG : H ≤ G) {T : Type} [AddCommGroup T] [Module ℤ_[l] T] (ρ : ↥G →* (T →ₗ[ℤ_[l]] T))
    (ρ' : ↥H →* (T →ₗ[ℤ_[l]] T)) (hρ : ∀ g, ρ' g = ρ (Subgroup.inclusion hHG g)) (a b : ℤ)
    [TopologicalSpace (TensorProduct ℤ_[l] T (Qab (AinfSub l) (xiU AI) a b))] (v c : ℕ)
    (hidx : H.relIndex G = l ^ v)
    (hT : TorsKilledBy (repQ AI H ρ' a b) (l : ℤ_[l]) ((l : ℤ_[l]) ^ c)) :
    TorsKilledBy (repQ AI G ρ a b) (l : ℤ_[l]) ((l : ℤ_[l]) ^ (v + c)) := by
  unfold repQ at hT ⊢
  exact tors_repX G H hHG ρ ρ' hρ _ _ a b l v c (Fact.out : l.Prime).ne_zero hidx hT
end GlobalTheory.TorsLL
