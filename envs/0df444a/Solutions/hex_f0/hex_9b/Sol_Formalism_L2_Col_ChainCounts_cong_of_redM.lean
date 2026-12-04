-- Prove2me | solution 1 for Formalism.L2.Col.ChainCounts.cong_of_redM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:08:23.986481+00:00
-- url     : https://prove2.me/submissions/c69d9d27-c57a-4d77-9814-8feb9af7e93f

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Theorems.hex_f6.hex_21.Thm_Formalism_L2_Col_ChainCounts_qOf_ne_zero
import Theorems.hex_96.hex_49.Thm_Formalism_L2_Col_ChainCounts_intAt_sub
import Theorems.hex_99.hex_1f.Thm_P2M_Formalism_L2_Col_ChainCounts_reduction_sub__2ebf7581cc28
import Theorems.hex_9d.hex_ed.Thm_Formalism_L2_Col_ChainCounts_mem_stabL_iff
import Theorems.hex_08.hex_62.Thm_Formalism_L2_Col_ChainCounts_mem_sclLat
import Theorems.hex_da.hex_cd.Thm_Formalism_L2_Col_ChainCounts_smul_mem_sclLat
import Theorems.hex_41.hex_47.Thm_Formalism_L2_Col_ChainCounts_basV_mem
import Theorems.hex_04.hex_f6.Thm_Formalism_L2_Col_ChainCounts_sum_basV
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Col.ChainCounts
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Col.ChainCounts
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} (hU : UnifAt P) {N : ℕ} {e : ℕ → ℤ} {κ κ' : Sp E N ≃ₗ[E] Sp E N}
    (hκ : κ ∈ stabL E N (LocE.sclLat P (qOf P) N e)) (hκ' : κ' ∈ stabL E N (LocE.sclLat P (qOf P) N e))
    (hred : redM P e κ = redM P e κ') :
    ∀ x ∈ LocE.sclLat P (qOf P) N e, ((qOf P : E))⁻¹ • ((κ⁻¹ * κ') x - x) ∈ LocE.sclLat P (qOf P) N e := by
  intro x hx
  have hq := qOf_ne_zero (E := E) P
  let T : Sp E N →ₗ[E] Sp E N := ((qOf P : E))⁻¹ • (κ'.toLinearMap - κ.toLinearMap)
  have hT : ∀ y, T y = ((qOf P : E))⁻¹ • (κ' y - κ y) := fun y => rfl
  have hbas : ∀ l', T (basV (qOf P) N e l') ∈ LocE.sclLat P (qOf P) N e := by
    intro l'
    rw [hT, mem_sclLat]
    intro l
    have hb := basV_mem (E := E) P N e l'
    have hu := (mem_sclLat P _ N e _).1 ((mem_stabL_iff.1 hκ' _).2 hb) l
    have hv := (mem_sclLat P _ N e _).1 ((mem_stabL_iff.1 hκ _).2 hb) l
    have hr : redP P (((qOf P : E) ^ e l.1)⁻¹ * κ' (basV (qOf P) N e l') l -
        ((qOf P : E) ^ e l.1)⁻¹ * κ (basV (qOf P) N e l') l) = 0 := by
      rw [reduction_sub' hu hv]
      have := congrFun (congrFun hred l) l'
      unfold redM at this
      rw [this, sub_self]
    have h3 := hU _ (intAt_sub hu hv) hr
    have key : ((qOf P : E) ^ e l.1)⁻¹ * ((qOf P : E)⁻¹ • (κ' (basV (qOf P) N e l') - κ (basV (qOf P) N e l'))) l =
        (((qOf P : E) ^ e l.1)⁻¹ * κ' (basV (qOf P) N e l') l - ((qOf P : E) ^ e l.1)⁻¹ * κ (basV (qOf P) N e l') l) /
          (qOf P : E) := by
      rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
    rw [key]
    exact h3
  have hTx : T x ∈ LocE.sclLat P (qOf P) N e := by
    rw [← sum_basV P N e x, map_sum]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [map_smul]
    exact smul_mem_sclLat ((mem_sclLat P _ N e x).1 hx l) (hbas l)
  have e1 : (κ⁻¹ * κ') x - x = κ⁻¹ (κ' x - κ x) := by
    rw [map_sub]
    show κ.symm (κ' x) - x = κ.symm (κ' x) - κ.symm (κ x)
    rw [LinearEquiv.symm_apply_apply]
  rw [e1, ← map_smul]
  exact (mem_stabL_iff.1 (Subgroup.inv_mem _ hκ) _).2 hTx
end Formalism.L2.Col.ChainCounts
