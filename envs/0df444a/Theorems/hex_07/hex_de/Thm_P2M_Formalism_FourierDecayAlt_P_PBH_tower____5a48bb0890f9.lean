-- Prove2me | Theorems.hex_07.hex_de.Thm_P2M_Formalism_FourierDecayAlt_P_PBH_tower____5a48bb0890f9
-- name    : P2M_Formalism_FourierDecayAlt_P_PBH_tower____5a48bb0890f9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:19:53.812675+00:00
-- url     : https://prove2.me/theorems/07de68da-f0f5-5ad2-8cad-f8ad36a960c1
-- title:
--   P2 M Formalism Fourier Decay Alt P PBH tower    5a48bb0890f9: P2 M Formalism Fourier Decay Alt P PBH tower    5a48bb0890f9
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBH tower    5a48bb0890f9 construction uses the P2 M Formalism Fourier Decay Alt P PBH tower    5a48bb0890f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/Tower.lean#L68-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/Tower.lean#L68-L71

import Definitions.hex_33.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockRelationTwistedHeight
import Definitions.hex_fa.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Tower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k : ℕ}
variable {r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem P2M_Formalism_FourierDecayAlt_P_PBH_tower____5a48bb0890f9 (T : D.LevTower k r Wp Wq) (j : ℕ) (hj : j + 1 ≤ r) (y : B.Mat k (r - (j + 1))) :
    (T.bs (j + 1)).π' y = (T.bs j).π' (D.castM (by omega : 1 + (r - (j + 1)) = r - j) (ιLev k 1 (r - (j + 1)) y)) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBH».«tower_π'» := P2M_Formalism_FourierDecayAlt_P_PBH_tower____5a48bb0890f9
