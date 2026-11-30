-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.jf_bigCell_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:44:19.496378+00:00
-- url     : https://prove2.me/submissions/dcf1321e-d752-4310-b024-6beca07f1b92

import Definitions.hex_11.hex_60.Def_Formalism_HermitianCurvature_StatementKB
import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_c4.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DensityConstantOfParts
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_2d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointnessPolynomiallyBounded
import Definitions.hex_43.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WittOrthonormalBasis
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Theorems.hex_fc.hex_f6.Thm_Formalism_FourierDecayAlt_P5_Rad_wCell_last_eq
import Theorems.hex_ce.hex_13.Thm_Formalism_FourierDecayAlt_P5_Rad_zetaL_last
import Theorems.hex_e0.hex_45.Thm_Formalism_FourierDecayAlt_P_BigCellHermitian_bigCell_mulVec_jV
import Theorems.hex_9f.hex_ff.Thm_Formalism_FourierDecayAlt_P_BigCellHermitian_herm_bigCell
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_c7.hex_73.Thm_Formalism_FourierDecayAlt_P_NFRadRedA_uwb_glev
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_87.hex_b0.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_emb_mem_UWb
import Theorems.hex_51.hex_68.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_emb_mulVec_jV
import Theorems.hex_77.hex_43.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_jV_wbPart
import Theorems.hex_1b.hex_10.Thm_Formalism_FourierDecayAlt_P_bruhat_big_cell_factorization


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
open Formalism.FourierDecayAlt.P.PBJ
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp))
    (hR : Top.IsRadOf P Bs 0 F) (c : Fin P.r → ℂ) (hc : ∀ a, c a ≠ 0) (ζ : ℂ)
    (hζ : Tz P.k P.r Bs.z * Tz P.k P.r Bs.z' < Complex.normSq ζ) :
    B.JF Bs F (bigCell P.k P.r c (Bs.μsec ζ)) = 0 := by
  have hsec := Bs.sec.2 ζ hζ
  have hμ : Bs.μsec ζ ∈ UH (Hb P.k) := hsec.1
  have hg : B2.embWb P.k P.r (Bs.μsec ζ) ∈ Q.Glev P.k P.r (Fin.last P.r) :=
    Formalism.FourierDecayAlt.P.NFRadRedA.uwb_glev (Formalism.FourierDecayAlt.P.TwoByOneBlock.emb_mem_UWb hμ)
  have e : herm (Hpk P.k P.r) (bigCell P.k P.r c (Bs.μsec ζ) *ᵥ Bs.z') Bs.z =
      Q.zetaL P.k P.r Bs.z Bs.z' (Fin.last P.r) (B2.embWb P.k P.r (Bs.μsec ζ)) := by
    rw [Formalism.FourierDecayAlt.P5.Rad.zetaL_last, ← Formalism.FourierDecayAlt.P.TwoByOneBlock.jV_wbPart Bs.z'_mem, Formalism.FourierDecayAlt.P.BigCellHermitian.bigCell_mulVec_jV,
      Formalism.FourierDecayAlt.P.TwoByOneBlock.emb_mulVec_jV]
  have hz : Q.zetaL P.k P.r Bs.z Bs.z' (Fin.last P.r) (B2.embWb P.k P.r (Bs.μsec ζ)) = ζ := by
    rw [← e, Formalism.FourierDecayAlt.P.BigCellHermitian.herm_bigCell _ _ Bs.z_mem Bs.z'_mem, hsec.2]
  have hdom : ((c, B2.embWb P.k P.r (Bs.μsec ζ)) : (Fin P.r → ℂ) × Q.Mx P.k P.r) ∈
      Q.DomR P.k P.r Bs.z Bs.z' := ⟨hc, hg, by unfold Q.GGl; rw [hz]; linarith⟩
  have h0 := hR _ hdom
  have hz0 : ((0 : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c
      (B2.embWb P.k P.r (Bs.μsec ζ)) = 0 := rfl
  rw [hz0] at h0
  unfold Q.resG at h0
  rw [Formalism.FourierDecayAlt.P5.Rad.wCell_last_eq, ← (Formalism.FourierDecayAlt.P.bruhat_big_cell_factorization P.k P.r c _).1] at h0
  rcases smul_eq_zero.1 h0.symm with h | h
  · exfalso
    rw [Complex.ofReal_eq_zero, Finset.prod_eq_zero_iff] at h
    obtain ⟨a, -, ha⟩ := h
    split_ifs at ha
    · exact pow_ne_zero _ (norm_ne_zero_iff.2 (hc a)) ha
    · exact one_ne_zero ha
  · exact h
end Formalism.FourierDecayAlt.P.PBM
