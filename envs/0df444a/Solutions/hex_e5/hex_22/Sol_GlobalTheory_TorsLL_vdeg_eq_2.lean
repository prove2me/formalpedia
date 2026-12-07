-- Prove2me | solution 2 for GlobalTheory.TorsLL.vdeg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:10:46.910994+00:00
-- url     : https://prove2.me/submissions/6ce25886-85c2-4e87-b5c6-eea19c11b780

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
import Theorems.hex_ce.hex_32.Thm_GlobalTheory_TorsLL_val_deg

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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (K : FinExt l) (s : ℕ) (LL : FinExt l)
    (h : Good K s LL) (m : ℕ) (hsm : s ≤ m) :
    vdegMs (sit D.loc HW l (D.locA l) K s LL h) m = m - s := by
  have h1 : ell (sit D.loc HW l (D.locA l) K s LL h) = l := (D.loc l).PD_p K
  have h2 : (sit D.loc HW l (D.locA l) K s LL h).W.s = s := (HW l).W_s K s LL h
  rw [vdegMs, h1, h2]
  exact val_deg K h.1 hsm
end GlobalTheory.TorsLL
