-- Prove2me | Theorems.hex_22.hex_66.Thm_Formalism_FourierDecayAlt_P_CutBP_jf_sub_thr
-- name    : Formalism.FourierDecayAlt.P.CutBP.jf_sub_thr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:45:13.268799+00:00
-- url     : https://prove2.me/theorems/2266048e-9cc9-5f85-be95-0d187daea92e
-- title:
--   Cut BP: jf sub thr
-- statement:
--   The Cut BP construction uses the jf sub thr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DominatedL2TruncationBoundHolds.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DominatedL2TruncationBoundHolds.lean#L19-L28

import Definitions.hex_3f.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFApxDom
import Definitions.hex_bd.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFApxDomThQ
import Definitions.hex_f1.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DominatedL2OperatorBoundHolds
import Definitions.hex_73.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DominatedL2TruncationBoundHolds
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.jf_sub_thr (D : B.RealPlaceData k r Wp Wq) {A : ℝ} (hT : JF.TransportedAlt k r A 0) {F G : B.Mat k r → (Wq →L[ℂ] Wp)}
    (hF : B.InCC A 0 F) (hG : B.InCC A 0 G) {h : B.Mat k r} (hh : h ∈ JF.Om k r D.z D.z') :
    B.JF D (fun g => F g - G g) h = B.JF D F h - B.JF D G h := by sorry
