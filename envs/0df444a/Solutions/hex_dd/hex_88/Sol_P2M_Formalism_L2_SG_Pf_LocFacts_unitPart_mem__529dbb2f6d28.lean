-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_LocFacts_unitPart_mem__529dbb2f6d28
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:58:01.816509+00:00
-- url     : https://prove2.me/submissions/f790e769-3d37-47d8-bc10-ec0dab7124b0

import Mathlib
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_5a.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_RingInverseAlgebraMap
import Definitions.hex_d6.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_TrDual
import Definitions.hex_3f.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_LGSmall
import Definitions.hex_31.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_T2SpaceOfNonarchimedeanLocalField
import Definitions.hex_7c.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_DApprox
import Definitions.hex_e4.hex_52.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocLatSat
import Definitions.hex_fa.hex_96.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocLatEq
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_25.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_DensInertDisplayHolds
import Definitions.hex_be.hex_0d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TrDualLoc
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_25.hex_bf.Thm_Formalism_HermitianLattices_Ext_L3_HU_IsUnif0_ne_zero
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_9f.hex_c7.Thm_Formalism_L2_SG_Pf_BBTie_bt_natF_unit
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b2.hex_83.Thm_PI_CntNotIntW_algMap_mem_O


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.LocFacts
open PI.CntNotIntW
variable {D : D7}
attribute [local instance] LocCP.factRes
variable (p : PlF D)
namespace Formalism.L2.SG.Pf.LocFacts
theorem _root_.solution : (D.s.atP p).ιE (uP p : D.host.E) ∈ (D.s.atP p).O := by
  have hE : (D.s.atP p).ιE (uP p : D.host.E) =
      algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((uP p : ℚ) : (D.s.atP p).Fp) := by
    rw [← map_ratCast (algebraMap D.host.F D.host.E), (D.s.atP p).compat, map_ratCast]
  rw [hE]
  apply algMap_mem_O D p
  have hℓ : (Loc.resChar p).Prime := (D.s.atP p).ellPrime.out
  have hg0 := D.host.g_prime 0
  have hg1 := D.host.g_prime 1
  have key : ∃ n : ℕ, ¬ Loc.resChar p ∣ n ∧ (uP p : ℚ) = 1 / n := by
    unfold uP gpart Lat.gS
    have h0 : (D.host.g 0 : ℚ) ≠ 0 := by exact_mod_cast hg0.ne_zero
    have h1 : (D.host.g 1 : ℚ) ≠ 0 := by exact_mod_cast hg1.ne_zero
    split_ifs with ha hb
    · refine ⟨D.host.g 1, fun hd => D.host.g_ne (ha.symm.trans ((Nat.prime_dvd_prime_iff_eq hℓ hg1).1 hd)), ?_⟩
      push_cast; field_simp
    · refine ⟨D.host.g 0, fun hd => ha ((Nat.prime_dvd_prime_iff_eq hℓ hg0).1 hd), ?_⟩
      push_cast; field_simp
    · refine ⟨D.host.g 0 * D.host.g 1, fun hd => ?_, by push_cast; field_simp⟩
      rcases (Nat.Prime.dvd_mul hℓ).1 hd with hd | hd
      · exact ha ((Nat.prime_dvd_prime_iff_eq hℓ hg0).1 hd)
      · exact hb ((Nat.prime_dvd_prime_iff_eq hℓ hg1).1 hd)
  obtain ⟨n, hn, hu⟩ := key
  obtain ⟨w, hw⟩ := BBTie.bt_natF_unit p n hn
  have hc := (D.s.atP p).char0
  have hn0 : (n : (D.s.atP p).Fp) ≠ 0 := right_ne_zero_of_mul_eq_one hw
  have : ((uP p : ℚ) : (D.s.atP p).Fp) = (w : (D.s.atP p).Fp) := by
    rw [hu]; push_cast
    field_simp
    linear_combination -hw
  rw [this]; exact w.2
end Formalism.L2.SG.Pf.LocFacts
