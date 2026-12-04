-- Prove2me | Theorems.hex_2d.hex_47.Thm_Formalism_FourierDecayAlt_P_CutBP_jf_congr_level
-- name    : Formalism.FourierDecayAlt.P.CutBP.jf_congr_level
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:07:19.574245+00:00
-- url     : https://prove2.me/theorems/2d47d922-ffdd-5d85-8dfd-00ffe5a1a20b
-- title:
--   Cut BP: jf congr level
-- statement:
--   The Cut BP construction uses the jf congr level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/cut_PtwCut.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/cut_PtwCut.lean#L17-L25

import Definitions.hex_73.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimEvT
import Definitions.hex_03.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLemB
import Definitions.hex_04.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnCVLocal
import Definitions.hex_31.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCV
import Definitions.hex_67.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_PtwCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Matrix MeasureTheory Filter Topology Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.jf_congr_level (Bs : B.RealPlaceData k r Wp Wq) {X Y : B.Mat k r → (Wq →L[ℂ] Wp)} {g : B.Mat k r}
    (hg : g ∈ B.GV k r) (h : ∀ x ∈ B.GV k r, Gf k r Bs.z Bs.z' x = Gf k r Bs.z Bs.z' g → X x = Y x) :
    B.JF Bs X g = B.JF Bs Y g := by sorry
