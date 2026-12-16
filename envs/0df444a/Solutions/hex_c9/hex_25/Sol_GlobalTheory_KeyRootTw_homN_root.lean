-- Prove2me | solution 1 for GlobalTheory.KeyRootTw.homN_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:49:08.187515+00:00
-- url     : https://prove2.me/submissions/673a95b0-fbed-4ab3-9eeb-c5b301900f01

import Mathlib
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_06.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMassSum
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_1f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KchMul
import Definitions.hex_c3.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FibreFramesOnModels
import Definitions.hex_79.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SupremumOnGoodPlaces
import Definitions.hex_3a.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyFamOne
import Definitions.hex_28.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniversalTripleFibreAtFramedPoint
import Definitions.hex_c4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitSectionThetaKeyRuleWeightFourStatement
import Definitions.hex_d0.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKeySectionFourthRootPerComponentStatement
import Definitions.hex_dd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeySectionNormComplexPointsEqTwoPiPowStatement
import Definitions.hex_9e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeySectionValuationBoundsDifferentStatement
import Definitions.hex_79.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMemCuspFormsOfBoundedSectionComponentStatement
import Definitions.hex_76.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdConjDifferentEqZero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_04.hex_5c.Thm_GlobalTheory_AllWt_even_wtOf
import Theorems.hex_d8.hex_ae.Thm_GlobalTheory_AllWt_homN_mul
import Theorems.hex_e2.hex_8d.Thm_GlobalTheory_AllWt_homN_nonneg
import Theorems.hex_68.hex_7f.Thm_GlobalTheory_AllWt_wtOf_add
import Theorems.hex_c4.hex_2e.Thm_GlobalTheory_AllWt_wtOf_zero
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_64.hex_59.Thm_GlobalTheory_KS_InvHom_inv_mul
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.FlatTw GlobalTheory.IndefiniteRowSideFullHecke.ComponentMassSum GlobalTheory.ShFam GlobalTheory.LamT GlobalTheory.KeyFourth GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects
open GlobalTheory GlobalTheory.KeyRootTw
namespace GlobalTheory.KeyRootTw
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (r : ℕ) (U : Unf Xo c σ r) (x : ℝ) (Z : Comp Xo c) (ρ : (Rul Xo c)ˣ) (K : Rul Xo c) (a : c.F) (C : ℝ), a ≠ 0 → 0 < C → idem Z * (ρ : Rul Xo c) ^ 4 = a • (idem Z * K) → (∀ k, ∀ y ∈ (U.X k).dom, homN U x (wtOf Dw 0 (-4)) K ⟨k, y⟩ = C) → ∀ z ∈ framesOn U Z, (∀ hz : z.2 ∈ (U.X z.1).dom, Tested (U.un z.1 ⟨z.2, hz⟩)) → homN U x (wtOf Dw 0 1) (idem Z * ((ρ⁻¹ : (Rul Xo c)ˣ) : Rul Xo c)) z = (‖σ a‖ * C) ^ (-(1 / 4) : ℝ) ∧ homN U x (wtOf Dw 0 (-1)) (idem Z * (ρ : Rul Xo c)) z = (‖σ a‖ * C) ^ ((1 / 4) : ℝ) := by
  intro E _ _ _ H Dw l Xo c σ r U x Z ρ K a C ha hC hρ hK z hz ht
  obtain ⟨hd, hl⟩ := hz
  have hA : 0 < ‖σ a‖ * C := mul_pos (norm_pos_iff.2 ((map_ne_zero σ).2 ha)) hC
  have h1 := homN_idem U x hd hl (ht hd)
  have hm : ∀ (m m' : ℤ) (f g : Rul Xo c), homN U x (wtOf Dw 0 (m + m')) (f * g) z =
      homN U x (wtOf Dw 0 m) f z * homN U x (wtOf Dw 0 m') g z := fun m m' f g => by
    rw [← homN_mul U x (even_wtOf _ _) (even_wtOf _ _) f g z hd, ← wtOf_add, add_zero]
  rw [← wtOf_zero (Dw := Dw)] at h1
  have h2 : homN U x (wtOf Dw 0 (-4)) (a • (idem Z * K)) z = ‖σ a‖ * C := by
    have := hm 0 (-4) (idem Z) K
    rw [zero_add, h1, one_mul] at this
    rw [homN_smul, this, hK z.1 z.2 hd]
  have hi := idem_mul_idem Z
  have h3 : homN U x (wtOf Dw 0 (-1)) (idem Z * (ρ : Rul Xo c)) z ^ 4 = ‖σ a‖ * C := by
    have e : idem Z * (ρ : Rul Xo c) ^ 4 = idem Z * (ρ : Rul Xo c) * (idem Z * (ρ : Rul Xo c)) *
        (idem Z * (ρ : Rul Xo c) * (idem Z * (ρ : Rul Xo c))) := by
      rw [mul_mul_mul_comm (idem Z), hi, mul_mul_mul_comm (idem Z), hi]; ring
    rw [← h2, ← hρ, e, show (-4 : ℤ) = (-1 + -1) + (-1 + -1) by norm_num, hm, hm]
    ring
  have h4 : homN U x (wtOf Dw 0 (-1)) (idem Z * (ρ : Rul Xo c)) z = (‖σ a‖ * C) ^ ((1 / 4) : ℝ) := by
    rw [← h3, ← Real.rpow_natCast, ← Real.rpow_mul (homN_nonneg _ _ _ _ _)]
    norm_num
  refine ⟨?_, h4⟩
  have h5 := hm 1 (-1) (idem Z * ((ρ⁻¹ : (Rul Xo c)ˣ) : Rul Xo c)) (idem Z * (ρ : Rul Xo c))
  rw [mul_mul_mul_comm, hi, Units.inv_mul, mul_one, add_neg_cancel, h1, h4] at h5
  rw [Real.rpow_neg hA.le]
  exact eq_inv_of_mul_eq_one_left h5.symm
end GlobalTheory.KeyRootTw
