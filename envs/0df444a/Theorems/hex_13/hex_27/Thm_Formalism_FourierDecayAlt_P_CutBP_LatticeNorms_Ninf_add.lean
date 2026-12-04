-- Prove2me | Theorems.hex_13.hex_27.Thm_Formalism_FourierDecayAlt_P_CutBP_LatticeNorms_Ninf_add
-- name    : Formalism.FourierDecayAlt.P.CutBP.LatticeNorms.Ninf_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:05:42.966605+00:00
-- url     : https://prove2.me/theorems/1327b47d-3355-5f20-b7ab-484d1dde703a
-- title:
--   Lattice Norms: Ninf add
-- statement:
--   The Lattice Norms construction uses the Ninf add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormSqUnitNormalizationLe.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormSqUnitNormalizationLe.lean#L24-L31

import Definitions.hex_f8.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellExpansionOfSubadditive
import Definitions.hex_04.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqUnitNormalizationLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants MeasureTheory Finset
open scoped ENNReal
noncomputable section
open Formalism.FourierDecayAlt.P.CutBP.LatticeNorms

theorem Formalism.FourierDecayAlt.P.CutBP.LatticeNorms.Ninf_add {n : ℕ} (x y : Fin n → ℤ) : Ninf (x + y) ≤ Ninf x + Ninf y := by sorry
