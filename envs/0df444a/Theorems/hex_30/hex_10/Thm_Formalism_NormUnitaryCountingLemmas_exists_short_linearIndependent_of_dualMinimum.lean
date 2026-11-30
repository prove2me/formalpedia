-- Prove2me | Theorems.hex_30.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_exists_short_linearIndependent_of_dualMinimum
-- name    : Formalism.NormUnitaryCountingLemmas.exists_short_linearIndependent_of_dualMinimum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T10:18:29.593947+00:00
-- url     : https://prove2.me/theorems/30108832-9c8e-4a1f-b69c-0ab634ee3717
-- title:
--   Norm Unitary Counting Lemmas: exists short linear Independent of dual Minimum
-- statement:
--   The Norm Unitary Counting Lemmas construction uses the exists short linear Independent of dual Minimum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/NormUnitaryBounds/DetPolynomialWeights/ShortIndependentVectorsOfDualMinimum.lean#L85-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/NormUnitaryBounds/DetPolynomialWeights/ShortIndependentVectorsOfDualMinimum.lean#L85-L209

import Definitions.hex_85.hex_49.Def_Formalism_NormUnitaryBounds_Statement
import Definitions.hex_45.hex_c5.Def_Formalism_NormUnitaryBounds_DetPolynomialWeights_ExistsNeZeroNormLeRankDivOfDualMinimum
import Definitions.hex_71.hex_26.Def_Formalism_LatticeSlopes_CovolAntiSameRank
import Definitions.hex_5d.hex_0e.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_DiscreteTopologyOfLe
import Definitions.hex_52.hex_c5.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_SaturationProperties
import Definitions.hex_f4.hex_2d.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_DegQuot
import Definitions.hex_0f.hex_34.Def_Formalism_NormUnitaryBounds_DetPolynomialWeights_ShortIndependentVectorsOfDualMinimum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Submodule
noncomputable section
open Formalism Formalism.NormUnitaryCountingLemmas
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem Formalism.NormUnitaryCountingLemmas.exists_short_linearIndependent_of_dualMinimum (M : Submodule ℤ E) [hMd : DiscreteTopology M]
    (hspan : span ℝ (M : Set E) = ⊤) {l : ℝ} (hl : 0 < l)
    (hdual : ∀ y : E, y ≠ 0 → (∀ x ∈ M, ∃ z : ℤ, inner ℝ x y = (z : ℝ)) → l ≤ ‖y‖) :
    ∀ k, k ≤ finrank ℝ E → ∃ b : Fin k → E, (∀ i, b i ∈ M) ∧ LinearIndependent ℝ b ∧
      (∀ i, ‖b i‖ ^ 2 ≤ (finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) / l) ^ 2) ∧
      (∀ w ∈ span ℝ (Set.range b), ∃ z ∈ span ℤ (Set.range b),
        ‖w - z‖ ^ 2 ≤ (k : ℝ) * ((finrank ℝ E : ℝ) / l) ^ 2 / 4) := by sorry
