-- Prove2me | solution 1 for GlobalTheory.NModHigh.isoProj_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:29:59.651036+00:00
-- url     : https://prove2.me/submissions/57c6aef2-8d96-4769-bc8c-1aba166af2cc

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
import Theorems.hex_1d.hex_34.Thm_GlobalTheory_NModHigh_root_inertia_mul
import Theorems.hex_58.hex_1b.Thm_GlobalTheory_NModHigh_root_inertia_one
import Theorems.hex_db.hex_e9.Thm_GlobalTheory_NModHigh_norm_e
import Theorems.hex_df.hex_dc.Thm_GlobalTheory_NModHigh_isoProj_def
import Theorems.hex_64.hex_76.Thm_GlobalTheory_NModHigh_card_roots
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NModHigh
open PowerSeries GlobalTheory.BK GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
attribute [local instance] GlobalTheory.NModHigh._p2m_local_instance_17695aa011_300
namespace GlobalTheory.NModHigh
theorem _root_.solution {P : PhiMod O K l e a ι} (Δ : Descent P) (c : ZMod e) {v : Vec K a ι}
    (hv : v ∈ Δ.isotypic c) : isoProj Δ c v = v := by
  funext τ i
  rw [isoProj_def, Finset.sum_apply, Finset.sum_apply]
  have h1 : ∀ ζ : rootsOfUnity e K, (isoCoef l a c ζ • Δ.act (TameGal.inertia ζ) v) τ i =
      C ((e : K)⁻¹) * v τ i := by
    intro ζ
    rw [Pi.smul_apply', hv ζ τ]
    simp only [Pi.smul_apply, isoCoef, smul_eq_mul, smul_eq_C_mul]
    rw [← mul_assoc, ← map_mul, mul_assoc, ← mul_pow, ← root_inertia_mul, inv_mul_cancel,
      root_inertia_one, one_pow, mul_one]
  have he : (e : K) ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_e l a]; exact one_ne_zero)
  simp only [h1, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, card_roots l a, nsmul_eq_mul]
  rw [← mul_assoc, ← map_natCast (C (R := K)), ← map_mul, mul_inv_cancel₀ he, map_one, one_mul]
end GlobalTheory.NModHigh
