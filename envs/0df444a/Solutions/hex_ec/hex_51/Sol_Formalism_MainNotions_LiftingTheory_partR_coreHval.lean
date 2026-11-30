-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.partR_coreHval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:34:55.478909+00:00
-- url     : https://prove2.me/submissions/a20fe2b3-9e13-4106-a5c2-ff77a402b5b6

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Theorems.hex_79.hex_16.Thm_Formalism_MainNotions_LiftingTheory_v_zl
import Theorems.hex_4f.hex_cd.Thm_Formalism_MainNotions_LiftingTheory_gam_zl
import Theorems.hex_80.hex_0d.Thm_Formalism_MainNotions_LiftingTheory_partR_zpow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ad.hex_be.Thm_Formalism_WindowSums_arc_ZpowVal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {H : LocHW l P}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution {K : FinExt l} {s : ℕ} {LL : FinExt l} (h : Good K s LL)
    (hA : CaseA (H.W K s LL h)) : coreHval (H.W K s LL h) := by
  intro r hr
  obtain ⟨_, hs1, hl2⟩ := hA
  rw [H.W_s] at hs1
  rw [P.PD_p K] at hl2 ⊢
  obtain ⟨z, hz, hv⟩ := gam_zl (P := P) (H := H) h
  have hl3 : 2 ≤ l := (Fact.out : l.Prime).two_le
  have hj : (((l - 1) * r : ℕ) : ℤ) ≠ 0 := by
    have : 0 < (l - 1) * r := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this.ne'
  obtain ⟨hne, hval⟩ := Formalism.WindowSums.arc_ZpowVal l z s h.1 h.2.1 hv _ hj
  have hu : u₁ (H.W K s LL h) ^ r - 1 =
      algebraMap ℤ_[l] ↥(OL LL) (((z ^ (((l - 1) * r : ℕ) : ℤ) : ℤ_[l]ˣ) : ℤ_[l]) - 1) := by
    rw [map_sub, map_one, partR_zpow h z hz, zpow_natCast, Units.val_pow_eq_pow_val, pow_mul]
    unfold u₁
    rw [P.PD_p K]
  rw [hu, zl_map_O, v_zl P LL _ hne, hval, hs1, padicValInt.of_nat,
    padicValNat.mul (by omega) (by omega),
    padicValNat.eq_zero_of_not_dvd (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega), zero_add]
end Formalism.MainNotions.LiftingTheory
