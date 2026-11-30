-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremSFree_vanish_cc7a5be5dac3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:51:17.961825+00:00
-- url     : https://prove2.me/submissions/b94ac1f8-9284-4b48-b5a7-3cbbe18f24d4

import Mathlib
import Definitions.hex_27.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHFreeEmbedSt
import Definitions.hex_81.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHFreeDecompSt
import Definitions.hex_95.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHFreeIndepSt
import Definitions.hex_4e.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHCombContractSt
import Definitions.hex_78.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHCombCyclicSt
import Definitions.hex_08.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHFreeBadFiniteSt
import Definitions.hex_a1.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CechHcSubsingletonOfBij
import Definitions.hex_d8.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremSFree
import Theorems.hex_ae.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremSFree_embed_mem_cechBc_cdab47618b78
import Theorems.hex_20.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremSFree_cocycle_decomp_201b8517d253
import Theorems.hex_0e.hex_11.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremSFree_part_cyclic_9d3b54374777
import Theorems.hex_07.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremSFree_negSet_empty_1124663242db
import Theorems.hex_23.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremSFree_singOne_eq_zero_0ad56bd9f0cf
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_89.hex_07.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_cechHc_subsingleton_iff_e4b73b8f34d0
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry KHFree
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.Kleiman.KHTheoremSFree
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.Kleiman.KHTheoremSFree
theorem _root_.solution (hE : KHFreeEmbed.Statement) (hD : KHFreeDecomp.Statement) (hI : KHFreeIndep.Statement)
    (hC : KHCombContract.Statement) (hY : KHCombCyclic.Statement)
    (d c : K → ℤ) (n : ℕ) (hn : 1 ≤ n) (hcd : ∀ k, 0 ≤ c k + d k) :
    Subsingleton (KH.cechHc ι (fun c => KH.quotPart S (⊥ : Ideal (MRingOver S ι)) (c + d)) c n) := by
  rw [GroundTheory.Heights₂.Heights.HilbertSamuel.H1VanishingDevissage.cechHc_subsingleton_iff]
  intro z hz
  obtain ⟨A, f, hA, rfl, hcoc⟩ := cocycle_decomp hE hD hI hz
  refine Submodule.sum_mem _ fun a ha => embed_mem_cechBc hE (hA a ha) ?_
  obtain ⟨s, hs, hsb⟩ := part_cyclic hC hY a (hcoc a ha)
  by_cases h0 : s = 0
  · rwa [h0, zero_smul, sub_zero] at hs
  · have hJ := negSet_empty (hA a ha) (fun k => by simpa using hcd k) (hsb h0)
    rwa [singOne_eq_zero hJ hn, smul_zero, sub_zero] at hs
end GroundTheory.Heights₂.Heights.Kleiman.KHTheoremSFree
