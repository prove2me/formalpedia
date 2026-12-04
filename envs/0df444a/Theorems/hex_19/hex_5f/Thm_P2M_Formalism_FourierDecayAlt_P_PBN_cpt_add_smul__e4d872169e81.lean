-- Prove2me | Theorems.hex_19.hex_5f.Thm_P2M_Formalism_FourierDecayAlt_P_PBN_cpt_add_smul__e4d872169e81
-- name    : P2M_Formalism_FourierDecayAlt_P_PBN_cpt_add_smul__e4d872169e81
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:08:43.096634+00:00
-- url     : https://prove2.me/theorems/195fe846-c088-5563-8364-73b58df11072
-- title:
--   P2 M Formalism Fourier Decay Alt P PBN cpt add smul  e4d872169e81: P2 M Formalism Fourier Decay Alt P PBN cpt add smul  e4d872169e81
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBN cpt add smul  e4d872169e81 construction uses the P2 M Formalism Fourier Decay Alt P PBN cpt add smul  e4d872169e81 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TopFirstOfParts.lean#L44-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TopFirstOfParts.lean#L44-L57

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
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem P2M_Formalism_FourierDecayAlt_P_PBN_cpt_add_smul__e4d872169e81 (Bs : B.RealPlaceData k r Wp Wq) {F₁ F₂ : B.Mat k r → (Wq →L[ℂ] Wp)} (c : ℂ)
    (h₁ : KB.CptCoef Bs F₁) (h₂ : KB.CptCoef Bs F₂) : KB.CptCoef Bs (fun g => F₁ g + c • F₂ g) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBN».«cpt_add_smul'» := P2M_Formalism_FourierDecayAlt_P_PBN_cpt_add_smul__e4d872169e81
