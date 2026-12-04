-- Prove2me | Theorems.hex_31.hex_59.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_nuG__gq_f4752216cc0b
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_nuG__gq_f4752216cc0b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:36:11.6097+00:00
-- url     : https://prove2.me/theorems/315948e9-c484-58e1-987f-14eb6bd555d4
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Geom nu G  gq f4752216cc0b: P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Geom nu G  gq f4752216cc0b
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Geom nu G  gq f4752216cc0b construction uses the P2 M Formalism Fourier Decay Alt P Cut MP JA SSn Geom nu G  gq f4752216cc0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnGeomAtGq.lean#L141-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnGeomAtGq.lean#L141-L151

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

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_nuG__gq_f4752216cc0b {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z') {c : Fin r → ℂ}
    (hc : ∀ a, c a ≠ 0) (μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (ζ : ℂ)
    (h : (μsec ζ)ᴴ * Hb k * μsec ζ = Hb k) :
    nuG' z z' (bigCell k r c (μsec ζ)) = conj (phD c) • nu0' k r z z' μsec ζ := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«JA».«SSn».«Geom».«nuG'_gq» := P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_nuG__gq_f4752216cc0b
