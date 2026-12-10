-- Prove2me | Theorems.hex_40.hex_a0.Thm_Formalism_MainNotions_Proposition5Numerics_fock_smul_right
-- name    : Formalism.MainNotions.Proposition5Numerics.fock_smul_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T09:29:52.478656+00:00
-- url     : https://prove2.me/theorems/40a0f4a4-1c4a-5a82-b93f-339b1e2aa967
-- title:
--   Proposition5 Numerics: fock smul right
-- statement:
--   The Proposition5 Numerics construction uses the fock smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PickLem.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PickLem.lean#L84-L88

import Definitions.hex_18.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickDefs
import Definitions.hex_ae.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_Proposition5OfThreeParts
import Definitions.hex_26.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickLem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
variable {σ τ : Type} {Kf : Type} [Field Kf]

theorem Formalism.MainNotions.Proposition5Numerics.fock_smul_right (c : Kf) (F G : MvPolynomial σ Kf) : fock F (c • G) = c * fock F G := by sorry
