-- Prove2me | solution 1 for Formalism.MainNotions.BigCellDensity.repIndep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T18:23:38.804704+00:00
-- url     : https://prove2.me/submissions/a189d8d1-238c-4f35-8f12-882bfb00b14e

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_07.hex_8a.Def_Formalism_HermitianCurvature_BigCellVanishingOfCommute
import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_04.hex_3c.Def_Formalism_HermitianCurvature_StatementJF
import Definitions.hex_68.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDiagonalMap
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_40.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveOrbitOpen
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_84.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BigCellDensity
import Theorems.hex_32.hex_4d.Thm_Formalism_MainNotions_BigCellDensity_muR_ne_zero
import Theorems.hex_0d.hex_52.Thm_Formalism_MainNotions_BigCellDensity_ptMatN_swap
import Theorems.hex_72.hex_6f.Thm_Formalism_MainNotions_BigCellDensity_ptG_eq_GPoint
import Theorems.hex_8a.hex_43.Thm_Formalism_MainNotions_BigCellDensity_hsInner_eq
import Theorems.hex_41.hex_df.Thm_Formalism_MainNotions_BigCellDensity_hsNormSq_smul
import Theorems.hex_08.hex_90.Thm_Formalism_MainNotions_BigCellDensity_isOrbQuot_rescale
import Theorems.hex_f0.hex_c7.Thm_Formalism_MainNotions_BigCellDensity_orbJ_eq
import Theorems.hex_45.hex_67.Thm_Formalism_MainNotions_BigCellDensity_ptMatN_mono
import Theorems.hex_12.hex_68.Thm_Formalism_MainNotions_BigCellDensity_muR_conc
import Theorems.hex_61.hex_8f.Thm_Formalism_MainNotions_BigCellDensity_rootMeas_unique
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_01.hex_9f.Thm_Formalism_FourierDecayAlt_P_B2x9_swap
import Theorems.hex_a5.hex_bc.Thm_Formalism_FourierDecayAlt_P_Dx2_ptMatN_mono
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BigCellDensity
open MeasureTheory Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
open scoped InnerProductSpace
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
attribute [local instance] pairSp_borel
attribute [local instance] pairSpMt_borel
namespace Formalism.MainNotions.BigCellDensity
theorem _root_.solution (hCut : CutKFin) (hON : OrbJNormIndep) : RepIndep := by
  intro k0 r L Ds F γ hc hκ0 hκ1 hz hz' hπ hπ' hW hN hW' hK hdec hpos g₁ μ₁ ν₁ g₂ μ₂ ν₂ h₁ h₂
  have hp : Formalism.FourierDecayAlt.D.IsLocPt (γ.1.map Prod.swap) (r + 1) := isLocPt_swap γ
  have hcard_pos : (0 : ℝ) < Real.pi⁻¹ ^ (rootPat γ).card := by positivity
  set t : ℝ := (ENNReal.ofReal (Real.pi⁻¹ ^ (rootPat γ).card)).toReal with ht
  have htpos : 0 < t := by rw [ht, ENNReal.toReal_ofReal hcard_pos.le]; exact hcard_pos
  have hl0 : ENNReal.ofReal (Real.pi⁻¹ ^ (rootPat γ).card) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hcard_pos
  have key : ∀ (g : ThB.Mx (k0 + 1) r) (μ : Measure (Mt (k0 + 1) r)) (ν : Measure (PairSp (k0 + 1) r)),
      (IsPtRep L γ g ∧ IsRelStab L g ∧ IsRootMeas L γ g μ ∧ IsOrbQuot L g μ ν) →
      Zhat (k0 + 1) r Ds.z Ds.z' g = Formalism.FourierDecayAlt.D.ptMatN (γ.1.map Prod.swap) (r + 1) ∧
      (∃ θ, Formalism.FourierDecayAlt.D.IsNormCut Ds g (Formalism.FourierDecayAlt.D.muR Ds g (hp.2 ▸ Formalism.FourierDecayAlt.D.ptPerm (γ.1.map Prod.swap))) θ ∧
        Integrable (fun q => θ q • Formalism.FourierDecayAlt.D.orbIntegrand Ds g F q) Ds.μSS) ∧
      (Formalism.FourierDecayAlt.B.hsInner (Formalism.FourierDecayAlt.D.orbJ Ds g (Formalism.FourierDecayAlt.D.muR Ds g (hp.2 ▸ Formalism.FourierDecayAlt.D.ptPerm (γ.1.map Prod.swap))) F)
        (Formalism.FourierDecayAlt.D.orbJ Ds g (Formalism.FourierDecayAlt.D.muR Ds g (hp.2 ▸ Formalism.FourierDecayAlt.D.ptPerm (γ.1.map Prod.swap))) F)).re =
        t ^ 2 * hsNormSq (OrbInt L F g ν) := by
    intro g μ ν ⟨hrep, hrel, hroot, hq⟩
    have hZ' : Zhat (k0 + 1) r Ds.z Ds.z' g = Formalism.FourierDecayAlt.D.ptMatN (γ.1.map Prod.swap) (r + 1) := by
      rw [hz, hz', hrep.2, ptMatN_swap]
    have hZ : Zhat (k0 + 1) r Ds.z Ds.z' g = Formalism.FourierDecayAlt.C2.monoP (wPt γ) (dPt γ) := by rw [hZ', ptMatN_mono]
    have hμ := rootMeas_unique L Ds hz γ hrep.1 hZ hc μ hroot
    rw [hμ] at hq hroot
    have hq' := isOrbQuot_rescale L _ ENNReal.ofReal_ne_top hq
    have hconc : Formalism.FourierDecayAlt.D.muR Ds g (wPt γ) {x | Matrix.of x ∉ RStab (k0 + 1) r g} = 0 := muR_conc L Ds hz γ hrep.1 hZ
    have hne : Formalism.FourierDecayAlt.D.muR Ds g (wPt γ) ≠ 0 := by
      intro h0
      apply muR_ne_zero L hc γ g _ hroot
      rw [h0, smul_zero]
    have : SFinite (Formalism.FourierDecayAlt.D.muR Ds g (wPt γ)) := by
      unfold Formalism.FourierDecayAlt.D.muR
      infer_instance
    have hcut := hCut k0 r L Ds γ g hp F hc hz hz' hπ hπ' hW hN hW' hK hdec hpos hrep.1 hZ'
    have hJ := orbJ_eq L Ds hc hκ0 hκ1 hz hz' hπ hπ' hW hN hW' hrep.1 hrel hconc hne hq' F hcut
    refine ⟨hZ', hcut, ?_⟩
    have hsm : OrbInt L F g (ENNReal.ofReal (Real.pi⁻¹ ^ (rootPat γ).card) • ν) = t • OrbInt L F g ν := by
      unfold OrbInt
      rw [integral_smul_measure]
    show (Formalism.FourierDecayAlt.B.hsInner (Formalism.FourierDecayAlt.D.orbJ Ds g (Formalism.FourierDecayAlt.D.muR Ds g (wPt γ)) F)
      (Formalism.FourierDecayAlt.D.orbJ Ds g (Formalism.FourierDecayAlt.D.muR Ds g (wPt γ)) F)).re = _
    rw [hJ, hsm, ← hsInner_eq, ← hsNormSq, hsNormSq_smul]
  obtain ⟨hZ1, hc1, e1⟩ := key g₁ μ₁ ν₁ h₁
  obtain ⟨hZ2, hc2, e2⟩ := key g₂ μ₂ ν₂ h₂
  have hG : 0 < Formalism.FourierDecayAlt.D.ptG (Tz (k0 + 1) r Ds.z * Tz (k0 + 1) r Ds.z') r (γ.1.map Prod.swap) := by
    rw [ptG_eq_GPoint, hz, hz']
    exact hpos
  have hEq := hON (k0 + 1) r L.Wp L.Wq Ds F (γ.1.map Prod.swap) hp g₁ g₂ h₁.1.1 h₂.1.1 hZ1 hZ2 hG hc1 hc2
  rw [e1, e2] at hEq
  have ht2 : t ^ 2 ≠ 0 := by positivity
  exact mul_left_cancel₀ ht2 hEq
end Formalism.MainNotions.BigCellDensity
