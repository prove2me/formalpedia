-- Prove2me | Theorems.hex_0f.hex_04.Thm_GlobalTheory_TorRef_linA_of_dominant
-- name    : GlobalTheory.TorRef.linA_of_dominant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T17:51:11.80952+00:00
-- url     : https://prove2.me/theorems/0f048def-ee19-55e3-a392-a2172e273a57
-- title:
--   Tor Ref: lin A of dominant
-- statement:
--   The Tor Ref construction uses the lin A of dominant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SectionBasisDomainRelation.lean#L17-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SectionBasisDomainRelation.lean#L17-L48

import Mathlib
import Definitions.hex_4d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinOfIsPull
import Definitions.hex_6c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionPowerCalculusGeometricFibre
import Definitions.hex_15.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisRecombinationInvertibleMatrixTrait
import Definitions.hex_19.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SectionBasisDomainRelation
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LN GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorRef
open GlobalTheory.FramePull

theorem GlobalTheory.TorRef.linA_of_dominant {S : Scheme.{0}} {G : Over S} [Flat G.hom] {L : LB G.left} (hL : L.IsLB) {N : ℕ}
    {T T' B : Over S} (u : T' ⟶ T) [IsSchemeTheoreticallyDominant u.left] [QuasiCompact u.left] (h : T ⟶ B) {n : ℕ}
    (b : Fin n → LB.Sec (LPow G L (N : ℤ) B)) (c : Fin n → Γ(T.left, ⊤)) (a : Γ(T.left, ⊤))
    (s : LB.Sec (LPow G L (N : ℤ) T)) (s' : LB.Sec (LPow G L (N : ℤ) T')) (hs : IsPull u s s')
    (H : LinA G L N (u ≫ h) b (fun i => u.left.appTop.hom (c i)) (u.left.appTop.hom a) s') :
    LinA G L N h b c a s := by sorry
