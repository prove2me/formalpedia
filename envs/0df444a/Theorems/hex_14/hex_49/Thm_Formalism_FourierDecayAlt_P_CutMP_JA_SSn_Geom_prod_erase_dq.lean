-- Prove2me | Theorems.hex_14.hex_49.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_prod_erase_dq
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.prod_erase_dq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T18:33:06.990578+00:00
-- url     : https://prove2.me/theorems/1449b050-192b-544d-b685-c2fa7e5f5ccc
-- title:
--   Geom: prod erase dq
-- statement:
--   The Geom construction uses the prod erase dq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnGeomAtGq.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnGeomAtGq.lean#L41-L47

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_35.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDecomposition
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Matrix Formalism.REAL Formalism.QuantumDeterminants PI.UnitaryGroupMassFormula.GsFr
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.prod_erase_dq (z z' : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ)
    (μ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    ∏ j ∈ Finset.univ.erase (Fin.last r), dq k r z z' c μ j = ∏ i, c i := by sorry
