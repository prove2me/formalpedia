-- Prove2me | Theorems.hex_43.hex_5e.Thm_GlobalTheory_HenselSquare_isAdicComplete_integers
-- name    : GlobalTheory.HenselSquare.isAdicComplete_integers
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:54:03.185957+00:00
-- url     : https://prove2.me/theorems/435ebdab-433b-5389-8845-41809700dc72
-- title:
--   Hensel Square: is Adic Complete integers
-- statement:
--   The Hensel Square construction uses the is Adic Complete integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsSquareOneAddFourMul.lean#L11-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsSquareOneAddFourMul.lean#L11-L39

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_46.hex_45.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsAbsoluteValueOfIsDiscreteValuationRing
import Definitions.hex_92.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSquareOneAddFourMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.HenselSquare
open IsDedekindDomain.HeightOneSpectrum IsLocalRing Polynomial

theorem GlobalTheory.HenselSquare.isAdicComplete_integers (F : Type) [Field F] [NumberField F] (u : HeightOneSpectrum (𝓞 F)) :
    IsAdicComplete (maximalIdeal (u.adicCompletionIntegers F)) (u.adicCompletionIntegers F) := by sorry
