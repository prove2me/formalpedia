-- Prove2me | solution 1 for GlobalTheory.InvariantLift.mem_GKs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:18:44.538053+00:00
-- url     : https://prove2.me/submissions/8c0b6007-a35b-4a60-b0ea-507b5aa955d0

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinf
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_aa.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationally
import Theorems.hex_ed.hex_05.Thm_GlobalTheory_InvariantLift_le_val
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d5.hex_01.Thm_GlobalTheory_Cyc_cyc_basic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InvariantLift
open TensorProduct Module
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
namespace GlobalTheory.InvariantLift
theorem _root_.solution {l : ℕ} [Fact l.Prime] (P : LocPrime l) (HW : LocHW l P) (K : FinExt l) (s : ℕ)
    (LL : FinExt l) (h : Good K s LL) (j : ℕ) (hj : s ≤ j) (g : ↥(GK K)) (hg : (g : GQ l) ∈ Gj K j) :
    g ∈ (HW.W K s LL h).GKs := by
  rw [(HW.W K s LL h).GKs_def, HW.W_s, P.PD_χ, ← map_one (algebraMap ℚ_[l] ↥LL.1), ← map_sub]
  apply le_val
  have h0 : (g : GQ l) ∈ (K0 K).fixingSubgroup := fun x => hg ⟨x.1, (le_sup_left : K0 K ≤ Ks K j) x.2⟩
  have h1 := (((GlobalTheory.Cyc.cyc_basic l P.χQ P.χQ_cyc).2.2 K g h0).1 j).mp hg
  refine h1.trans (zpow_le_zpow_right₀ ?_ (by omega))
  exact_mod_cast (Fact.out : l.Prime).one_le
end GlobalTheory.InvariantLift
