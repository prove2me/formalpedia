-- Prove2me | solution 1 for CompanionTheory.BpCpt.NFId.fold_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:29:08.464757+00:00
-- url     : https://prove2.me/submissions/9795c1dc-6f68-4046-8097-52ebd4d2c61d

import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_d0.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCutoffLimit
import Definitions.hex_d9.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERAsm
import Definitions.hex_1f.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjAsm
import Definitions.hex_28.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjS
import Definitions.hex_fe.hex_d5.Def_CompanionTheory_AutomorphicTheory_CompactTopologicalForms_JacobiFieldSquareIntegrable
import Theorems.hex_53.hex_52.Thm_Formalism_FourierDecayAlt_P5_Rad_glev0
import Theorems.hex_97.hex_06.Thm_Formalism_FourierDecayAlt_P_CapelliUnderIntegral_glev0
import Theorems.hex_39.hex_ed.Thm_Formalism_FourierDecayAlt_P_CellSmoothness_glev0
import Theorems.hex_ff.hex_19.Thm_Formalism_FourierDecayAlt_P_CutBP_fold_ckOn
import Theorems.hex_1b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_glev0
import Theorems.hex_75.hex_dc.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_good_Tc
import Theorems.hex_bf.hex_82.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_smooth_of_ck
import Theorems.hex_5d.hex_53.Thm_Formalism_FourierDecayAlt_P_JFxB_glev0
import Theorems.hex_41.hex_9e.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_lin
import Theorems.hex_b4.hex_7b.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_lin
import Theorems.hex_82.hex_9d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_lin
import Theorems.hex_04.hex_64.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralIdentities_glev0
import Theorems.hex_55.hex_dc.Thm_Formalism_FourierDecayAlt_P_Qx4_glev0
import Theorems.hex_2c.hex_91.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_glev0
import Theorems.hex_96.hex_47.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hX
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_a8.hex_b5.Thm_Formalism_FourierDecayAlt_P_WeylCellAction_glev0
import Theorems.hex_2c.hex_86.Thm_Formalism_FourierDecayAlt_P_WordKeyIdentity_glev0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.BpCpt CompanionTheory.BpCpt.NFId
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
namespace CompanionTheory.BpCpt.NFId
theorem _root_.solution (s : ℂ) {X Y : Mat k r → (Wq →L[ℂ] Wp)} (hX : CkOn ⊤ (GV k r) X) (hY : CkOn ⊤ (GV k r) Y) :
    ∀ (w : List C.Letter), ∀ g ∈ GV k r,
      fold s w (X + (1 : ℂ) • Y) g = (fold s w X + (1 : ℂ) • fold s w Y) g
  | [], _, _ => rfl
  | a :: w, g, hg => by
    have G := Dx1.LZ.good_Tc (k := k) (r := r) (E := Wq →L[ℂ] Wp) s (a.2 : ℂ)
    have h1 := G.loc (fold s w (X + (1 : ℂ) • Y)) (fun y => fold s w X y + (1 : ℂ) • fold s w Y y)
      (fun y hy => solution s hX hY w y hy.1.1) g (Dx1.LZ.glev0 hg)
    have h2 := G.lin (fold s w X) (fold s w Y) 1 (Dx1.LZ.smooth_of_ck (fold_ckOn s w X hX))
      (Dx1.LZ.smooth_of_ck (fold_ckOn s w Y hY)) g (Dx1.LZ.glev0 hg)
    exact h1.trans h2
end CompanionTheory.BpCpt.NFId
