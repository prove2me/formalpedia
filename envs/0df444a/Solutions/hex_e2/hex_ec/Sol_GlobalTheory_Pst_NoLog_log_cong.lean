-- Prove2me | solution 1 for GlobalTheory.Pst.NoLog.log_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:40:04.621807+00:00
-- url     : https://prove2.me/submissions/4da6cb42-872f-46f2-8f51-c0a1bf766bde

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_ec.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisGaloisActionFontaineTEqCyclotomic
import Definitions.hex_ac.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRGaloisInvariantsEqFinExt
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffEqMkRootT
import Definitions.hex_cc.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenAdd
import Definitions.hex_05.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyIntegral
import Definitions.hex_85.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSumFactorial
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_fb.hex_d5.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisIncl
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_b1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KummerNotCoboundary
import Theorems.hex_f1.hex_d6.Thm_GlobalTheory_MemLoc_LogFun_log_fun
import Theorems.hex_74.hex_79.Thm_GlobalTheory_MemLoc_Model_exists_isLogA
import Theorems.hex_3d.hex_30.Thm_GlobalTheory_MemLoc_TAct_eps_untilt
import Theorems.hex_39.hex_b2.Thm_GlobalTheory_MemLoc_TAct_iter_pow
import Theorems.hex_dd.hex_64.Thm_GlobalTheory_MemLoc_TAct_logA_mul
import Theorems.hex_9c.hex_7c.Thm_GlobalTheory_MemLoc_TAct_logA_pow
import Theorems.hex_ee.hex_16.Thm_GlobalTheory_MemLoc_TAct_zeta_pow
import Theorems.hex_af.hex_24.Thm_GlobalTheory_MemLoc_TateTwist_zeta_pow
import Theorems.hex_a5.hex_48.Thm_GlobalTheory_MemLoc_exists_isLogA
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.NoLog
variable {l : ℕ} [Fact l.Prime]
set_option allowUnsafeReducibility true in
attribute [local irreducible] Per.Acris Per.Bcris
namespace GlobalTheory.Pst.NoLog
theorem _root_.solution (C : Core l) (e : Per.Fl l) (d : ℤ_[l]) (y : Per.Acris l)
    (hr : ∀ m : ℕ, (rootT e m : ℂ_[l]) = algebraMap (Om l) ℂ_[l] (C.ζ m ^ (PadicInt.toZModPow m d).val))
    (hy : IsLogA e y) (m : ℕ) : ∃ w : Per.Acris l,
    y - ((PadicInt.toZModPow m d).val : Per.Acris l) * C.t = (l : Per.Acris l) ^ m * w := by
  haveI : NeZero (l ^ m) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have he1 : e.untilt = 1 := Subtype.ext (by
    have := hr 0
    rw [C.ζ_zero, one_pow, map_one] at this
    exact this)
  have hrm := hr m
  set a := (PadicInt.toZModPow m d).val with ha
  obtain ⟨b, hb⟩ : ∃ b, a + b = l ^ m := Nat.exists_eq_add_of_le (ZMod.val_lt _).le |>.imp fun _ h => h.symm
  set em := ((frobeniusEquiv (Per.Fl l) l).symm)^[m] C.ε with hem
  set fm := ((frobeniusEquiv (Per.Fl l) l).symm)^[m] e with hfm
  have hε := TAct.eps_untilt C
  have hr1 : ((em.untilt : Per.OC l) : ℂ_[l]) = algebraMap (Om l) ℂ_[l] (C.ζ m) := C.ε_root m
  have hr2 : ((fm.untilt : Per.OC l) : ℂ_[l]) = algebraMap (Om l) ℂ_[l] (C.ζ m ^ a) := hrm
  have he : (fm * em ^ b).untilt = 1 := by
    rw [map_mul, map_pow]
    apply Subtype.ext
    push_cast
    rw [hr1, hr2, ← map_pow, ← map_mul, ← pow_add, hb, TAct.zeta_pow, map_one]
  obtain ⟨z, _, hz, -, -⟩ := exists_isLogA l _ he
  have h1 := TAct.logA_pow C.j_cris he hz (l ^ m)
  have h2 := TAct.logA_mul C.j_cris he1 (by rw [map_pow, hε, one_pow]) hy
    (TAct.logA_pow C.j_cris hε C.t_log b)
  have h3 : (fm * em ^ b) ^ (l ^ m) = e * C.ε ^ b := by
    rw [mul_pow, ← pow_mul, mul_comm b, pow_mul, hem, hfm, TAct.iter_pow, TAct.iter_pow]
  rw [h3] at h1
  have h4 := (LogFun.log_fun l _ _ (by rw [map_mul, he1, map_pow, hε, one_pow, one_mul]) h1).1 _ h2
  refine ⟨z - C.t, ?_⟩
  have h5 : (a : Per.Acris l) + b = (l : Per.Acris l) ^ m := by
    exact_mod_cast congrArg (Nat.cast : ℕ → Per.Acris l) hb
  push_cast at h4
  linear_combination h4 - C.t * h5
end GlobalTheory.Pst.NoLog
