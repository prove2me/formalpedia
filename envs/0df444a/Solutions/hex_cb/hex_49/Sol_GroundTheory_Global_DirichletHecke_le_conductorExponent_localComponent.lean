-- Prove2me | solution 1 for GroundTheory.Global.DirichletHecke.le_conductorExponent_localComponent
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:44:49.417385+00:00
-- url     : https://prove2.me/submissions/c18d344d-0c99-4941-9156-934ea4e4a28a

import Mathlib
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
import Definitions.hex_ef.hex_47.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticDirichletConductor
import Theorems.hex_9d.hex_d9.Thm_GroundTheory_Global_Circle_noSmallSubgroups
import Theorems.hex_cc.hex_1d.Thm_GroundTheory_Global_DirichletHecke_coe_heckeCharacter_finiteEmbedding_inv_val
import Theorems.hex_dc.hex_8e.Thm_GroundTheory_Global_DirichletHecke_continuous_localComponent
import Theorems.hex_c4.hex_a1.Thm_GroundTheory_Global_DirichletHecke_mem_unitsLevel_iff
import Theorems.hex_b9.hex_cc.Thm_GroundTheory_Global_DirichletHecke_norm_inv_sub_one
import Theorems.hex_18.hex_76.Thm_GroundTheory_Global_HeckeCharacter_localComponent_apply
import Theorems.hex_fa.hex_9f.Thm_GroundTheory_Global_HeckeCharacter_toIdele_apply
import Theorems.hex_64.hex_e2.Thm_GroundTheory_Global_unitsLevel_le_ker_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option autoImplicit false
set_option maxSynthPendingDepth 1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology WithZero
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
theorem solution (hχ : χ.IsPrimitive) (v : HeightOneSpectrum (𝓞 ℚ)) :
    N.factorization (prime v) ≤
      conductorExponent v ((heckeCharacter χ).localComponent v : (v.adicCompletion ℚ)ˣ →* Circle) := by
  set p := prime v with hp
  set k := N.factorization p with hk
  have hpp : p.Prime := Fact.out
  by_cases hv : p ∣ N
  swap
  · rw [hk, Nat.factorization_eq_zero_of_not_dvd hv]
    exact Nat.zero_le _
  have hk1 : 1 ≤ k := hpp.factorization_pos_of_dvd (NeZero.ne N) hv
  by_contra hlt
  push Not at hlt
  have hker : unitsLevel v (k - 1) ≤
      ((heckeCharacter χ).localComponent v : (v.adicCompletion ℚ)ˣ →* Circle).ker :=
    (unitsLevel_le_ker_iff v Circle.noSmallSubgroups _ (continuous_localComponent χ v)).2 (by omega)
  have hdvd : N / p ∣ N := Nat.div_dvd_of_dvd hv
  have hpow : p ^ k = p * p ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk1]
  have he : N / p = p ^ (k - 1) * (N / p ^ k) := by
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self N p]
    rw [← hk, hpow, mul_assoc, Nat.mul_div_cancel_left _ hpp.pos]
  have hpk : p ^ (k - 1) ∣ N / p := he ▸ dvd_mul_right _ _
  have hcompl : N / p ^ k ∣ N / p := he ▸ dvd_mul_left _ _
  have hf : χ.FactorsThrough (N / p) := by
    refine (DirichletCharacter.factorsThrough_iff_ker_unitsMap hdvd).2 fun b hb ↦ ?_
    have hbN : ZMod.castHom hdvd (ZMod (N / p)) (b : ZMod N) = 1 := congrArg Units.val hb
    set m : ℕ := (b : ZMod N).val with hm
    have hcop : p.Coprime m :=
      (Nat.Coprime.coprime_dvd_right hv (ZMod.val_coe_unit_coprime b)).symm
    have hnm : ‖(m : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 hcop
    have hm0 : (m : ℚ_[p]) ≠ 0 := norm_ne_zero_iff.1 (by rw [hnm]; exact one_ne_zero)
    have hmN : ((N / p : ℕ) : ℤ) ∣ (m : ℤ) - 1 := by
      refine (ZMod.intCast_eq_intCast_iff_dvd_sub 1 m (N / p)).1 ?_
      rw [Int.cast_one, Int.cast_natCast, hm, ← map_natCast (ZMod.castHom hdvd (ZMod (N / p))),
        ZMod.natCast_zmod_val, hbN]
    have hb' : ZMod.unitsMap (Nat.ordCompl_dvd N p) b = 1 := by
      refine Units.ext ?_
      change ZMod.castHom (Nat.ordCompl_dvd N p) (ZMod (N / p ^ k)) (b : ZMod N) = 1
      rw [← ZMod.natCast_zmod_val (b : ZMod N), map_natCast, ← hm]
      have h := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (m : ℤ) (N / p ^ k)).2
        ((Int.natCast_dvd_natCast.2 hcompl).trans hmN)
      rw [Int.cast_one, Int.cast_natCast] at h
      exact h.symm
    have hmp : ((p : ℤ) ^ (k - 1)) ∣ (m : ℤ) - 1 :=
      (Int.natCast_dvd_natCast.2 hpk).trans (by exact_mod_cast hmN)
    have hnorm1 : ‖(m : ℚ_[p]) - 1‖ ≤ ((p : ℝ) ^ (k - 1))⁻¹ := by
      have h := (Padic.norm_int_le_pow_iff_dvd ((m : ℤ) - 1) (k - 1)).2 hmp
      rw [zpow_neg, zpow_natCast] at h
      exact_mod_cast h
    let a : (v.adicCompletion ℚ)ˣ :=
      Units.map (padicRingEquiv v).symm.toMonoidHom (Units.mk0 (m : ℚ_[p]) hm0)⁻¹
    have ha : padicRingEquiv v (a : v.adicCompletion ℚ) = (m : ℚ_[p])⁻¹ := by
      simp only [a, Units.coe_map, Units.val_inv_eq_inv_val, Units.val_mk0]
      exact RingEquiv.apply_symm_apply _ _
    obtain ⟨-, hval⟩ := coe_heckeCharacter_finiteEmbedding_inv_val χ hv b hb' ha
    have hmem : a ∈ unitsLevel v (k - 1) := by
      rw [mem_unitsLevel_iff, ha, norm_inv, hnm, inv_one, norm_inv_sub_one hnm]
      exact ⟨rfl, hnorm1⟩
    have h1 : (heckeCharacter χ).localComponent v a = 1 := hker hmem
    rw [HeckeCharacter.localComponent_apply, HeckeCharacter.toIdele_apply] at h1
    rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one, ← hval, h1,
      Circle.coe_one]
  have hc := χ.conductor_dvd_of_mem_conductorSet hf
  rw [hχ] at hc
  have hle := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_neZero N) hv) hpp.pos) hc
  have hlt' := Nat.div_lt_self (Nat.pos_of_neZero N) hpp.one_lt
  omega
