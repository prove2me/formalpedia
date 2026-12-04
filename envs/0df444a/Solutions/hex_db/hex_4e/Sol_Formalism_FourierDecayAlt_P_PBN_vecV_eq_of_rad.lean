-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBN.vecV_eq_of_rad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:43:28.878192+00:00
-- url     : https://prove2.me/submissions/c9884ba7-71bf-4e9b-8f82-e7d59ea9cb3a

import Definitions.hex_84.hex_55.Def_Formalism_HermitianCurvature_StatementHeads
import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_14.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThetaCompactSupport
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_b7.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftClosedUnderOperations
import Definitions.hex_53.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellValues
import Definitions.hex_a1.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadJFExists
import Definitions.hex_ae.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbJConvCpt
import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Theorems.hex_e6.hex_c6.Thm_Formalism_FourierDecayAlt_P_PBN_cpt_sub
import Theorems.hex_bc.hex_cb.Thm_Formalism_FourierDecayAlt_P_PBN_vecV_sub
import Theorems.hex_d2.hex_a4.Thm_Formalism_FourierDecayAlt_P_PBN_isRadOf_sub
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBN
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBN
theorem _root_.solution (hDC : KB.DensC) {P : M.Par} (p : KB.Pl P Wp Wq) {F₁ F₂ : B.Mat P.k P.r → (Wq →L[ℂ] Wp)}
    (h₁ : KB.CptCoef p.T.base F₁) (h₂ : KB.CptCoef p.T.base F₂) {Φ : Q.RadSp P.k P.r p.T.base.z p.T.base.z' p.T.base.π p.T.base.π'}
    (hΦ₁ : Top.IsRadOf P p.T.base Φ F₁) (hΦ₂ : Top.IsRadOf P p.T.base Φ F₂) (a : C.LPt) : p.V F₁ a = p.V F₂ a := by
  have h0 := isRadOf_sub p.T.base h₁ h₂ hΦ₁ hΦ₂
  rw [sub_self] at h0
  have hv := hDC Wp Wq P p _ (cpt_sub p.T.base h₁ h₂) h0 a
  have e := vecV_sub p.T.base p.ν' p.m₀ a h₁ h₂
  unfold KB.Pl.V at hv ⊢
  rw [e] at hv
  exact sub_eq_zero.1 hv
end Formalism.FourierDecayAlt.P.PBN
