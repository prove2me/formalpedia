-- Prove2me | solution 1 for GlobalTheory.HodgeGenDesc.isGenerated_of_isGenerated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:06:50.888787+00:00
-- url     : https://prove2.me/submissions/1d360291-5052-43e7-99bc-460d0c31fe18

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_b1.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonModification
import Definitions.hex_2e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SemiabelianExtensionNormalModel
import Definitions.hex_fd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartDenseProOpen
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_95.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoQuotToImOmegaLieOfSplit
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_e6.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeBundleGeneratedOfModelIso
import Theorems.hex_b9.hex_b3.Thm_GlobalTheory_HodgeGenDesc_lbIso_hodge_pull
import Theorems.hex_ab.hex_85.Thm_GlobalTheory_HodgeGenDesc_isGenerated_of_pull
import Theorems.hex_c2.hex_31.Thm_GlobalTheory_HodgeGenDesc_exists_common_modification
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_7e.hex_76.Thm_GlobalTheory_AbelianLocusNormalisation_isProper_of_isProjOver
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_73.hex_41.Thm_GlobalTheory_HodgeDominates_exists_common_modification
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_f7.hex_b6.Thm_GlobalTheory_IsAmpleLB_of_lbIso
import Theorems.hex_c7.hex_c8.Thm_GlobalTheory_IsBig_of_lbIso
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_IsGenerated_of_lbIso
import Theorems.hex_d3.hex_5b.Thm_GlobalTheory_IsNef_of_lbIso
import Theorems.hex_a5.hex_f8.Thm_GlobalTheory_IsPsEff_of_lbIso
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_6a.hex_ec.Thm_GlobalTheory_LieVB_isVB_omega_of_isGrpPullback
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_ad.hex_b0.Thm_GlobalTheory_SchemeWords_isProper_of_isProjOver
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_97.hex_a9.Thm_GlobalTheory_SpreadAb_isProper_of_isProjOver
import Theorems.hex_b0.hex_06.Thm_GlobalTheory_ThetaDescent_isProper_of_isProjOver
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_22.Thm_GlobalTheory_WeightPoint_HasWtGen_of_lbIso
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_65.hex_d8.Thm_ReciprocityTheory_PGsh_Up_FrobeniusGroupField_proj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim GlobalTheory.SiegelTor GlobalTheory.ZM GlobalTheory.CM GlobalTheory.Models GlobalTheory.CechPic
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.HodgeGenDesc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {R : Type} [CommRing R] {ω : R →+* c.F}
namespace GlobalTheory.HodgeGenDesc
theorem _root_.solution (hω : IsDedFrac ω) (Y C : Model Xo c ω) {g N : ℕ}
    (hY : GlobalTheory.VB.IsVB (GlobalTheory.LieVB.omega Y.t.G) g) (hC : GlobalTheory.VB.IsVB (GlobalTheory.LieVB.omega C.t.G) g)
    (h : IsGenerated (lbPow (hodge C.t.G g) N)) : IsGenerated (lbPow (hodge Y.t.G g) N) := by
  obtain ⟨Z, p, p', G, _, φ, ψ, _, hp, h₁, h₂⟩ := exists_common_modification hω Y C
  have := GlobalTheory.ThetaDescent.isProper_of_isProjOver Y.proj
  have : CompactSpace Y.X := QuasiCompact.compactSpace_of_compactSpace Y.s
  have := Y.t.semi.separated
  have := C.t.semi.separated
  have l₁ : (hodge Y.t.G g).IsLB := hY.isLB_det
  have l₂ : (hodge C.t.G g).IsLB := hC.isLB_det
  have l₃ : (hodge G g).IsLB := (GlobalTheory.LieVB.isVB_omega_of_isGrpPullback h₁ hY).isLB_det
  have e₁ := (cls_eq_iff (pull_isLB l₁ p) l₃).2 (lbIso_hodge_pull h₁ hY)
  have e₂ := (cls_eq_iff (pull_isLB l₂ p') l₃).2 (lbIso_hodge_pull h₂ hC)
  rw [cls_pull l₁] at e₁
  rw [cls_pull l₂] at e₂
  refine isGenerated_of_pull p hp ((h.pull p').of_lbIso (pull_isLB (isLB_lbPow l₁ N) p)
    ((cls_eq_iff (pull_isLB (isLB_lbPow l₁ N) p) (pull_isLB (isLB_lbPow l₂ N) p')).1 ?_))
  rw [cls_pull (isLB_lbPow l₁ N), cls_pull (isLB_lbPow l₂ N), cls_lbPow l₁, cls_lbPow l₂, map_nsmul, map_nsmul, e₁, e₂]
end GlobalTheory.HodgeGenDesc
