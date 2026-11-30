-- Prove2me | Theorems.hex_46.hex_be.Thm_Formalism_MainNotions_LeviCoordinates_haar_eq_smul_cayley_image
-- name    : Formalism.MainNotions.LeviCoordinates.haar_eq_smul_cayley_image
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:21:28.797488+00:00
-- url     : https://prove2.me/theorems/46bea049-31a1-5f73-a045-70574aa02be4
-- title:
--   Levi Coordinates: haar eq smul cayley image
-- statement:
--   The Levi Coordinates construction uses the haar eq smul cayley image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/FramedTwoCoboundaries.lean#L86-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/FramedTwoCoboundaries.lean#L86-L93

import Definitions.hex_58.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_IdempotentTranslateMeasurable
import Definitions.hex_f4.hex_59.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_SigmaFiniteRestrictSubgroup
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_84.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FramedTwoCoboundaries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}

theorem Formalism.MainNotions.LeviCoordinates.haar_eq_smul_cayley_image {P : Mat k r} (hP : IsCayleyU k r ε P) {μ : Measure (Formalism.QuantumDeterminants.Mt k r)}
    (hμ : IsHaarOn (Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r)) μ) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ = c • (Formalism.REAL.muG ε).map (cayleyEmbedding P) := by sorry
