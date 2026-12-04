-- Prove2me | Theorems.hex_0e.hex_66.Thm_Formalism_FourierDecayAlt_P_TBBx5_isExt_minusW
-- name    : Formalism.FourierDecayAlt.P.TBBx5.isExt_minusW
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:43:43.453731+00:00
-- url     : https://prove2.me/theorems/0e66f797-aaba-5f7a-a14b-22f792eca87b
-- title:
--   TBBx5: is Ext minus W
-- statement:
--   The TBBx5 construction uses the is Ext minus W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OnePointBasisFundamentalDomainVolume.lean#L144-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OnePointBasisFundamentalDomainVolume.lean#L144-L152

import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_81.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftDegreeLemmas
import Definitions.hex_a3.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeAtMinusW
import Definitions.hex_d9.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeNeZeroComplex
import Definitions.hex_54.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairingTriangular
import Definitions.hex_bc.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OnePointBasisFundamentalDomainVolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TBBx5
open Formalism.FourierDecayAlt Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal ComplexOrder
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.TBBx5.isExt_minusW (P : M.Par) (l0 : ℕ) (Y : Finset ℝ) (N K : ℕ) (w : List C.Letter) (ys : List ℝ)
    (hN : w.length + K ≤ N) (hK : ys.length = K) (hY : ∀ y ∈ ys, y ∈ Y) (hc : KB.CutWord P l0 (KB.minusW ys w)) :
    TBB.IsExt P l0 Y N K w (KB.minusW ys w) := by sorry
