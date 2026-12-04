-- Prove2me | Theorems.hex_45.hex_bc.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_LT_adjComm_at
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.LT.adjComm_at
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:48:28.057531+00:00
-- url     : https://prove2.me/theorems/45bc498b-0375-5751-af78-1d2f071614ca
-- title:
--   LT: adj Comm at
-- statement:
--   The LT construction uses the adj Comm at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJALocToolsTheta.lean#L101-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJALocToolsTheta.lean#L101-L155

import Definitions.hex_67.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_JA_LocLemmas
import Definitions.hex_b7.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStable2
import Definitions.hex_8c.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjCont
import Definitions.hex_04.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointLeibnizExpansion
import Definitions.hex_6a.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfExhaustOfAvgCutoff
import Definitions.hex_a9.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableGerm
import Definitions.hex_61.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGCut
import Definitions.hex_50.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocToolsTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.LT
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutMP.JA.LT.adjComm_at (hAC : Formalism.FourierDecayAlt.P.CutMP.JA.FFS.AdjComm) (D : B.RealPlaceData k r Wp Wq) (Θ : B.DiffOp k r Wp Wq)
    (hSC : B.SmoothCoef (B.GPos D) Θ) (hC : B.Commutes D (B.GPos D) Θ) (F : B.Mat k r → (Wq →L[ℂ] Wp))
    (hF : B.CkOn ⊤ (B.GV k r) F) (p : B.SS k r) (hp : D.inSS p) (g : B.Mat k r) (hg : g ∈ B.GPos D) :
    B.opAdj Θ (B.rho D p F) g = B.rho D p (B.opAdj Θ F) g := by sorry
