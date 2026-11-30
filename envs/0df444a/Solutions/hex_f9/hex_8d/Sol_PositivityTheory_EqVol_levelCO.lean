-- Prove2me | solution 1 for PositivityTheory.EqVol.levelCO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:41:46.510857+00:00
-- url     : https://prove2.me/submissions/01af52d8-ce59-4f41-b6f8-9aa2156096f5

import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_87.hex_76.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultilinearSubMem
import Definitions.hex_5e.hex_a1.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_InclAdInjective
import Definitions.hex_b7.hex_7d.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_CongCompactOpen
import Definitions.hex_e8.hex_28.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisBis
import Definitions.hex_20.hex_d0.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_DiagMulVecTmul
import Theorems.hex_3d.hex_33.Thm_PositivityTheory_EqVol_exists_smul_mem
import Theorems.hex_50.hex_14.Thm_PositivityTheory_EqVol_isLat_smul
import Theorems.hex_28.hex_b5.Thm_PositivityTheory_EqVol_incl_mem_hat
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_88.hex_40.Thm_PositivityTheory_EqVol_congCompactOpen
import Theorems.hex_92.hex_df.Thm_PositivityTheory_EqVol_topRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cmp
open scoped TensorProduct
namespace PositivityTheory.EqVol
theorem _root_.solution (hH : HatCompactOpen) : LevelCO := by
  intro F E _ _ _ _ _ N c J Λ 𝔞 hΛ h𝔞
  obtain ⟨h1, h2, h3⟩ := topRing F E
  choose m hm hm' using fun i : Fin N => exists_smul_mem hΛ (Pi.single i 1)
  have hM : ((∏ i, m i : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => hm i)
  obtain ⟨hc, ho⟩ := congCompactOpen (Adf F E) N _ _ (hH F E N Λ hΛ).1 (hH F E N Λ hΛ).2
    (hH F E N _ (isLat_smul hΛ h𝔞)).2 ⟨Units.map (inclAd F E).toMonoidHom (Units.mk0 _ hM), fun i => by
      have := incl_mem_hat (F := F) (Λ := Λ.toAddSubgroup)
        (Λ.smul_of_tower_mem (∏ j ∈ Finset.univ.erase i, m j) (hm' i))
      convert this using 1
      funext j
      show (Pi.single i (inclAd F E ((∏ i, m i : ℕ) : E)) : Fin N → Adf F E) j = _
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      by_cases h : j = i
      · subst h
        simp
      · simp [Pi.single_eq_of_ne h]⟩
  have hcl : IsClosed (SUA c J : Set (GL (Fin N) (Adf F E))) := by
    refine IsClosed.inter (isClosed_eq ?_ continuous_const)
      (s₂ := {g : GL (Fin N) (Adf F E) | Matrix.GeneralLinearGroup.det g = 1}) ?_
    · exact (Units.continuous_val.matrix_transpose.matrix_mul continuous_const).matrix_mul
        (Units.continuous_val.matrix_map (h3 c))
    · simp only [Units.ext_iff]
      exact isClosed_eq Units.continuous_val.matrix_det continuous_const
  exact ⟨inf_le_left, hc.inter_left hcl, _, ho, Set.inter_comm _ _⟩
end PositivityTheory.EqVol
