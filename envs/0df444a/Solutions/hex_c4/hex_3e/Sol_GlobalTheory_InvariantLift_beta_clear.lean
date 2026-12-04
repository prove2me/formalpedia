-- Prove2me | solution 1 for GlobalTheory.InvariantLift.beta_clear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:19:00.041886+00:00
-- url     : https://prove2.me/submissions/272fc56b-dc53-475f-b868-6e8dca15c957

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
import Theorems.hex_b1.hex_4e.Thm_GlobalTheory_InvariantLift_eE_coe
import Theorems.hex_22.hex_40.Thm_GlobalTheory_InvariantLift_xiU_coe
import Theorems.hex_9c.hex_f4.Thm_GlobalTheory_InvariantLift_beta_eE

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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
variable (u : (P.R.BdR)ˣ)
variable (hu : (u : P.R.BdR) = iD AI AI.ξ)
include hu
namespace GlobalTheory.InvariantLift
theorem _root_.solution (a : ℤ) (N : ℕ) (hN : 0 ≤ a + N) (m : ↥(Mxi (AinfSub l) (xiU AI) a)) :
    ∃ y : Ainf l, inclW l AI.ξ ^ N * (m : WCb l) = inclW l y ∧
      (u : P.R.BdR) ^ N * beta AI u a m = iD AI y := by
  obtain ⟨y, rfl⟩ := (eE AI a).surjective m
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hN
  refine ⟨AI.ξ ^ n * y, ?_, ?_⟩
  · rw [eE_coe, map_mul, map_pow, ← xiU_coe, ← mul_assoc, ← Units.val_pow_eq_pow_val,
      ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add, ← hn,
      add_comm]
  · rw [beta_eE, map_mul, map_pow, ← hu, ← mul_assoc, ← Units.val_pow_eq_pow_val,
      ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add, ← hn,
      add_comm]
end GlobalTheory.InvariantLift
