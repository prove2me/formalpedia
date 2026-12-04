-- Prove2me | Theorems.hex_08.hex_cd.Thm_Formalism_FourierDecayAlt_P_CutSE_RhvRPf_partialProduct_succ
-- name    : Formalism.FourierDecayAlt.P.CutSE.RhvRPf.partialProduct_succ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:32:44.318002+00:00
-- url     : https://prove2.me/theorems/08cddc9c-cf10-5809-aef3-bde4474dbe80
-- title:
--   Rhv RPf: partial Product succ
-- statement:
--   The Rhv RPf construction uses the partial Product succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSRhvR.lean#L54-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSRhvR.lean#L54-L60

import Definitions.hex_61.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSRhR
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Definitions.hex_ff.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSRhvR
import Theorems.hex_9a.hex_ad.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_rowP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
open Formalism.FourierDecayAlt.P.CutSE.RhvRPf
open RhRPf

theorem Formalism.FourierDecayAlt.P.CutSE.RhvRPf.partialProduct_succ {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : R.LevelData A r) (Y : ℂ) (n : ℕ) (h : n < r) :
    rowP L Y (n + 1) = rowP L Y n * (L.Tvl Y ⟨n, h⟩)ᵀ := by sorry
