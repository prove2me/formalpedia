-- Prove2me | Theorems.hex_28.hex_b5.Thm_Formalism_FourierDecayAlt_P_CutHB_dmin_mMap_hi
-- name    : Formalism.FourierDecayAlt.P.CutHB.dmin_mMap_hi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:54:11.178508+00:00
-- url     : https://prove2.me/theorems/28b54759-a1d3-58d8-a20f-95931feee568
-- title:
--   Cut HB: dmin m Map hi
-- statement:
--   The Cut HB construction uses the dmin m Map hi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHBPts.lean#L141-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHBPts.lean#L141-L154

import Definitions.hex_e3.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHB2
import Definitions.hex_da.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointCornerScaledSingleComm
import Definitions.hex_75.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceContOn
import Definitions.hex_a6.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostermanDensityOfParts
import Definitions.hex_7b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddedGroupMeasurePreserving
import Definitions.hex_cd.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGLet
import Definitions.hex_7f.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLNf
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_c2.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UwClosedSubgroup
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_3b.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHBPts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ContDiff ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.PBQ
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutHB.dmin_mMap_hi {k J ρ : ℕ} (z z' : Fin (2 * (J + ρ) + k + 1) → ℂ) (hz : inWb k (J + ρ) z)
    (hz' : inWb k (J + ρ) z') (Z : Matrix (Fin J) (Fin J) ℂ) (γ : B.Mat k ρ) (l : ℕ) (hl : l ≤ ρ + 1) :
    Dmin k (J + ρ) z z' (U.mMap k J ρ Z γ) ⟨J + l, by omega⟩ =
      Z.det * Dmin k ρ (U.lowV k J ρ z) (U.lowV k J ρ z') γ ⟨l, by omega⟩ := by sorry
