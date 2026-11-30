-- Prove2me | solution 1 for UpperTheory.P2.over_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T23:59:53.849785+00:00
-- url     : https://prove2.me/submissions/e1ab1ba1-279d-4bca-948c-a6a5432dd6c7

import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoDefs
import Definitions.hex_ad.hex_5d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AffineLineHomExistsUniqueOfGlobalSection
import Definitions.hex_1f.hex_e6.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MultiplicativeGroupHomExistsUniqueOfUnit
import Definitions.hex_3f.hex_e2.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LocallyIsUnitOrIsUnitOfSpanPairEqTop
import Definitions.hex_07.hex_0d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EpiFreeBiprodDescOfZariskiLocallySurjective
import Definitions.hex_ee.hex_57.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoChart
import Theorems.hex_34.hex_e1.Thm_UpperTheory_P2_ws_mk
import Theorems.hex_87.hex_30.Thm_UpperTheory_P2_affineLine_hom_ext
import Theorems.hex_5a.hex_51.Thm_UpperTheory_P2_mkW_ps
import Theorems.hex_8d.hex_35.Thm_UpperTheory_P2_mkW_pe
import Theorems.hex_a5.hex_73.Thm_UpperTheory_P2_mkW_pc
import Theorems.hex_c8.hex_fe.Thm_UpperTheory_P2_pe_cA
import Theorems.hex_1b.hex_b1.Thm_UpperTheory_P2_pe_cB
import Theorems.hex_82.hex_d8.Thm_UpperTheory_P2_a_cA
import Theorems.hex_b6.hex_0b.Thm_UpperTheory_P2_a_cB
import Theorems.hex_36.hex_42.Thm_UpperTheory_P2_cu_cA
import Theorems.hex_19.hex_43.Thm_UpperTheory_P2_cu_cB
import Theorems.hex_7b.hex_35.Thm_UpperTheory_P2_over_w
import Theorems.hex_da.hex_04.Thm_UpperTheory_P2_q_unit
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_0a.hex_af.Thm_UpperTheory_P2_isPullback_of_sx
import Theorems.hex_d1.hex_ce.Thm_UpperTheory_multiplicativeGroup_hom_existsUnique_of_unit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


attribute [local simp] UpperTheory.P2.mkW_ps
attribute [local simp] UpperTheory.P2.mkW_pe
attribute [local simp] UpperTheory.P2.mkW_pc

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.P2
variable {E : Spc}
variable (q : ℕ) [NeZero q]
variable {q}
variable {p : ℕ} {T : Scheme.{0}} (y : Sx (WS E (Gq q)) p T)
namespace UpperTheory.P2
theorem _root_.solution (hE : Inv q E) : IsPullback (cA (E := E) q) (cB q) (gch 0) (gch 1) := by
  refine isPullback_of_sx (over_w) ?_ ?_
  · intro p T x x' h1 h2
    have hc : ∀ k, cu pc x k = cu pc x' k := by
      intro k
      rw [← cu_cB x k, ← cu_cB x' k, h2]
    have ht : tv q x = tv q x' := by
      apply Units.ext
      rw [← a_cB x, ← a_cB x', h2]
    refine ws_ext ?_ ?_ hc
    · exact (UpperTheory.multiplicativeGroup_hom_existsUnique_of_unit q T (q_unit hE (x.map pe)) (tv q x)).unique rfl ht.symm
    · rw [← pe_cB x, ← pe_cB x', h2]
  · intro p T s t h
    have he : s.map pe = t.map pe := by
      rw [← gch_pe 0 s, ← gch_pe 1 t, h]
    have h0 : ∀ k, cu pc s k = (pt ps t).appTop.hom tA * cu pc t k := by
      intro k
      rw [← vx_gch_self 0 s k, h, vx_gch_other 1 0 (by decide)]
    have h1 : ∀ k, (pt ps s).appTop.hom tA * cu pc s k = cu pc t k := by
      intro k
      rw [← vx_gch_other 0 1 (by decide) s k, h, vx_gch_self]
    have hst : (pt ps s).appTop.hom tA * (pt ps t).appTop.hom tA = 1 := by
      have := h1 0
      rw [h0 0, ← mul_assoc] at this
      exact (cu_unit pc t 0).mul_left_inj.1 (this.trans (one_mul _).symm)
    let τ : (Γ(T, ⊤))ˣ := ⟨(pt ps t).appTop.hom tA, (pt ps s).appTop.hom tA, by rw [mul_comm]; exact hst, hst⟩
    obtain ⟨sτ, hτ, -⟩ := UpperTheory.multiplicativeGroup_hom_existsUnique_of_unit q T (q_unit hE (t.map pe)) τ
    obtain ⟨x, e1, e2, e3⟩ := ws_mk (E := E) sτ (t.map pe) (t.map pc)
    have htv : tv q x = τ := by
      unfold tv
      rw [e1, hτ]
    have hcu : ∀ k, cu pc x k = cu pc t k := by
      intro k
      unfold cu
      rw [e3]
    refine ⟨x, ws_ext ?_ ?_ ?_, ws_ext ?_ ?_ ?_⟩
    · exact affineLine_hom_ext (by rw [a_cA, htv]; rfl)
    · rw [pe_cA, e2, he]
    · intro k
      rw [cu_cA, htv, hcu, h0]
    · exact affineLine_hom_ext (by rw [a_cB, htv])
    · rw [pe_cB, e2]
    · intro k
      rw [cu_cB, hcu]
end UpperTheory.P2
