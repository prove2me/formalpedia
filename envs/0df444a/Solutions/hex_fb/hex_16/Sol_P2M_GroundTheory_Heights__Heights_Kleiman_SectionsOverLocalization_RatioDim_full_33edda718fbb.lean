-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RatioDim_full_33edda718fbb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:34:25.734135+00:00
-- url     : https://prove2.me/submissions/9f5f053f-621c-430e-806a-16285279ea9c

import Mathlib
import Definitions.hex_68.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestFurther
import Definitions.hex_ba.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RenameBaseHomogeneousComponent
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_60.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsAlgebraicAdjoin
import Theorems.hex_13.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RatioDim_ker_phi_729a97fb0562
import Theorems.hex_6b.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RatioDim_transcendental_eta_5c742a4f73cc
import Theorems.hex_2b.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RatioDim_isAlgebraic_adjoin_4b1ff576080f
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Arith_Abelian_Jacobian_ringKrullDim_eq_trdeg
import Theorems.hex_cd.hex_41.Thm_GroundTheory_Arith_Abelian_Jacobian_trdeg_eq_of_isFractionRing
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
noncomputable section
open RatioDim
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace RatioDim
theorem _root_.solution : RatioDim.Statement := by
  intro k _ N m W hW hH j hj hrat
  have := hW
  set R := NumbersDVR.MRing (graphIdx N m) k ⧸ W
  set L := FractionRing R
  set A := (phi W).range
  have hb : IsTranscendenceBasis A (fun _ : Unit => eta W j) :=
    (algebraicIndependent_unique_type_iff.mpr (transcendental_eta W hH j hj)).isTranscendenceBasis_iff_isAlgebraic.mpr
      (isAlgebraic_adjoin W j hrat)
  have h1 : Algebra.trdeg A L = 1 := by
    simpa using hb.lift_cardinalMk_eq_trdeg.symm
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  have : FaithfulSMul k A := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k A).injective
  have hkA : Algebra.trdeg k A = Algebra.trdeg k (Kleiman.Poly k N ⧸ W.comap (baseRen k N m)) := by
    rw [← ker_phi]
    exact (Ideal.quotientKerEquivRange (phi W)).trdeg_eq.symm
  have htot : Algebra.trdeg k R = Algebra.trdeg k (Kleiman.Poly k N ⧸ W.comap (baseRen k N m)) + 1 := by
    rw [← GroundTheory.Arith.Abelian.Jacobian.trdeg_eq_of_isFractionRing (k := k) (A := R) L,
      ← trdeg_add_eq k A (A := L), h1, hkA]
  change ringKrullDim R = ringKrullDim (Kleiman.Poly k N ⧸ W.comap (baseRen k N m)) + 1
  rw [GroundTheory.Arith.Abelian.Jacobian.ringKrullDim_eq_trdeg k (A := R),
    GroundTheory.Arith.Abelian.Jacobian.ringKrullDim_eq_trdeg k (A := Kleiman.Poly k N ⧸ W.comap (baseRen k N m)),
    htot, map_add, map_one]
  rfl
end RatioDim
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
