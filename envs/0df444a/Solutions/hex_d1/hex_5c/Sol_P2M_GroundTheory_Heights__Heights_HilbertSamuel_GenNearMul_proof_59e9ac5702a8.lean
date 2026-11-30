-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_proof_59e9ac5702a8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:40:47.337291+00:00
-- url     : https://prove2.me/submissions/627413e3-c4f7-484a-ae01-c35861dadeb5

import Mathlib
import Definitions.hex_67.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNearMul
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_c5.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenNearMul
import Theorems.hex_cb.hex_65.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_prodCochain_mem_38a501f571ef
import Theorems.hex_49.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_isMultiHomog_pow_755ce14292e1
import Theorems.hex_bb.hex_35.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_chartMon_homog_ce1c9ca492aa
import Theorems.hex_72.hex_12.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_chartMon_mem_0f6708b2e12d
import Theorems.hex_2c.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_exists_div_b61b1510ced9
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_80.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_isMultiHomog_mul_cbf4b44d761d
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace GenNearMul
theorem _root_.solution : GenNearMul.Statement := by
  intro S _ K _ _ ι _ _ M _ _ _ _ 𝓜 W d n f g δ γ h𝓜 hW hf hg hM hO I x hx
  classical
  let c : ∀ k, ι k := fun k => (I.2.1 k).choose
  have hc : ∀ k, c k ∈ I.1 k := fun k => (I.2.1 k).choose_spec
  have hP := GenNearMul.chartMon_mem (S := S) hc fun k => (n k).toNat
  have hN := GenNearMul.chartMon_mem (S := S) hc fun k => (-n k).toNat
  obtain ⟨y, hy, hxy⟩ := GenNearMul.exists_div hW h𝓜 I.1 _ _ hP hN (GenNearMul.chartMon_homog _ _)
    (GenNearMul.chartMon_homog _ _) hx
  have hn : ∀ k, n k + ((-n k).toNat : ℤ) = ((n k).toNat : ℤ) := fun k => by
    have := Int.toNat_sub_toNat_neg (n k)
    omega
  have hw : LocalizedModule.mk (Ideal.Quotient.mk W (GenNearMul.chartMon (S := S) c fun k => (n k).toNat))
      (⟨_, hN⟩ : KH.cellMon S I.1) ∈ KH.locPart ι (KH.quotPart S W) (KH.cellMon S I.1) n := by
    refine Submodule.subset_span ⟨_, ⟨_, hN⟩, fun k => (-n k).toNat, GenNearMul.chartMon_homog _ _,
      Submodule.subset_span ⟨_, ⟨fun k => ?_, ?_⟩, rfl⟩, rfl⟩
    · rw [Pi.add_apply, hn k]
      exact Int.natCast_nonneg _
    · convert GenNearMul.chartMon_homog (S := S) c (fun k => (n k).toNat) using 2
      simp only [Pi.add_apply, hn, Int.toNat_natCast]
  obtain ⟨a, t, e, r, p, z, ht, hth, hp, hz, hyz⟩ := hM I y hy
  obtain ⟨b, t', e', r', q, u, ht', ht'h, hq, hu, hwu⟩ := hO I _ hw
  refine ⟨a + b, t * t', e + e', r * r',
    fun i => f ^ b * g ^ a * p (finProdFinEquiv.symm i).1 * q (finProdFinEquiv.symm i).2,
    fun i => GenNearMul.prodCochain hW (u (finProdFinEquiv.symm i).2) (z (finProdFinEquiv.symm i).1),
    mul_mem ht ht', GenTwistGenerated.isMultiHomog_mul hth ht'h, fun i => ?_,
    fun i => GenNearMul.prodCochain_mem hW h𝓜 (hu _) (hz _), ?_⟩
  · have h1 := GenTwistGenerated.isMultiHomog_mul (GenTwistGenerated.isMultiHomog_mul
      (GenTwistGenerated.isMultiHomog_mul (GenNearMul.isMultiHomog_pow hf b) (GenNearMul.isMultiHomog_pow hg a))
      (hp (finProdFinEquiv.symm i).1)) (hq (finProdFinEquiv.symm i).2)
    convert h1 using 1
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [← hxy]
    have key : ((f * g) ^ (a + b) * (t * t')) • GenNearMul.locMul _ hW
          (LocalizedModule.mk (Ideal.Quotient.mk W (GenNearMul.chartMon (S := S) c fun k => (n k).toNat))
            (⟨_, hN⟩ : KH.cellMon S I.1)) y =
        (f ^ b * g ^ a) • GenNearMul.locMul _ hW ((g ^ b * t') •
          LocalizedModule.mk (Ideal.Quotient.mk W (GenNearMul.chartMon (S := S) c fun k => (n k).toNat))
            (⟨_, hN⟩ : KH.cellMon S I.1)) ((f ^ a * t) • y) := by
      simp only [map_smul, LinearMap.smul_apply, smul_smul]
      congr 1
      ring
    rw [key, hwu, hyz]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, GenNearMul.prodCochain]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [mul_assoc (f ^ b * g ^ a)]
end GenNearMul
end GroundTheory.Heights₂.Heights.HilbertSamuel
