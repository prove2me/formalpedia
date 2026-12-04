-- Prove2me | solution 1 for GlobalTheory.Pst.NoLog.log_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:59:40.642842+00:00
-- url     : https://prove2.me/submissions/530f523e-1783-4fb2-b9dc-ac416dd14f26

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
import Theorems.hex_e2.hex_ec.Thm_GlobalTheory_Pst_NoLog_log_cong
import Theorems.hex_db.hex_fb.Thm_GlobalTheory_MemLoc_acris_basic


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
theorem _root_.solution (C : Core l) (e : Per.Fl l) (x : ℤ_[l]) (y : Per.Acris l)
    (hr : ∀ m : ℕ, (rootT e m : ℂ_[l]) = algebraMap (Om l) ℂ_[l] (C.ζ m ^ (PadicInt.toZModPow m x).val))
    (hy : IsLogA e y) : y = algebraMap (Per.Ainf l) (Per.Acris l) (Per.zA l x) * C.t := by
  haveI := (acris_basic l).1
  rw [IsHausdorff.eq_iff_smodEq (I := Ideal.span {(l : Per.Acris l)})]
  intro m
  obtain ⟨w, hw⟩ := log_cong C e x y hr hy m
  haveI : NeZero (l ^ m) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have hk : x - ((PadicInt.toZModPow m x).val : ℤ_[l]) ∈
      RingHom.ker (PadicInt.toZModPow m : ℤ_[l] →+* ZMod (l ^ m)) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton'] at hk
  obtain ⟨c, hc⟩ := hk
  have hc' := congrArg ((algebraMap (Per.Ainf l) (Per.Acris l)).comp (Per.zA l)) hc
  rw [map_mul, map_sub, map_pow, map_natCast, map_natCast, RingHom.comp_apply, RingHom.comp_apply] at hc'
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  refine ⟨w - algebraMap (Per.Ainf l) (Per.Acris l) (Per.zA l c) * C.t, ?_⟩
  linear_combination - hw - C.t * hc'
end GlobalTheory.Pst.NoLog
