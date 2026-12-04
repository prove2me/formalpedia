-- Prove2me | Theorems.hex_06.hex_69.Thm_Formalism_FourierDecayAlt_P_TBBx5_sum_le_max
-- name    : Formalism.FourierDecayAlt.P.TBBx5.sum_le_max
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T18:43:54.634775+00:00
-- url     : https://prove2.me/theorems/06691d4b-b1f2-54be-83bf-58c7938c45e0
-- title:
--   TBBx5: sum le max
-- statement:
--   The TBBx5 construction uses the sum le max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OnePointBasisFundamentalDomainVolume.lean#L233-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OnePointBasisFundamentalDomainVolume.lean#L233-L240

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

theorem Formalism.FourierDecayAlt.P.TBBx5.sum_le_max {ι : Type} [Fintype ι] [Nonempty ι] (c g : ι → ℝ) (L : ℝ) (hc : ∀ n, 0 ≤ c n)
    (hg : ∀ n, 0 ≤ g n) (hL : ∑ n, c n ≤ L) : ∃ n₀, ∑ n, c n * g n ≤ L * g n₀ := by sorry
