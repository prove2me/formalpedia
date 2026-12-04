-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PotUnr.crys_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:19:06.006213+00:00
-- url     : https://prove2.me/submissions/e9cd065c-0037-4f64-ba2f-4ee04f507ba3

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_57.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIsCrysAndJumpEqZero
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentsCrystallineLettersFinrank
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_b6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDataComparison
import Definitions.hex_b3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescent
import Definitions.hex_ef.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedCharIsCrystallineHodgeTateZero
import Definitions.hex_f6.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCharactersDeRhamJumpZero
import Theorems.hex_97.hex_02.Thm_GlobalTheory_UnramifiedRep_isCrys_and_jump_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PotUnr
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module GlobalTheory.UnramifiedCrys GlobalTheory.Cyc
open scoped Topology
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.PotUnr
theorem _root_.solution (P : LocPrime l) (AI : LocAinf l P) (Ti : LocTied l P AI) (K LL : FinExt l) (ρ : Representation ↥LL.1 ↥(GK K) (Fin 1 → ↥LL.1))
    (μ : ↥(GK K) → ↥LL.1) (hρ : ∀ g x, ρ g x = μ g • x) (hμ : Continuous μ) (hO : ∀ g, μ g ∈ OL LL)
    (hI : ∀ g ∈ IK K, μ g = 1) : IsCrys (P.PD K) ρ :=
  (GlobalTheory.UnramifiedRep.isCrys_and_jump_eq_zero l P AI Ti K LL (lineLoc K LL ρ μ hρ hμ hO)
    (fun g hg (x : Fin 1 → ↥LL.1) => (hρ g x).trans (by rw [hI g hg, one_smul]))).1
end GlobalTheory.CompanionTheory.PotUnr
