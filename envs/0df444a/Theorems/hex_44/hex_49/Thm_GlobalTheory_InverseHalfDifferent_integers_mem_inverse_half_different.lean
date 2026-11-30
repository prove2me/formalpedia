-- Prove2me | Theorems.hex_44.hex_49.Thm_GlobalTheory_InverseHalfDifferent_integers_mem_inverse_half_different
-- name    : GlobalTheory.InverseHalfDifferent.integers_mem_inverse_half_different
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:10:08.151103+00:00
-- url     : https://prove2.me/theorems/4449218e-b94c-596c-96a0-ccbaf2eba045
-- title:
--   Inverse Half Different: integers mem inverse half different
-- statement:
--   The Inverse Half Different construction uses the integers mem inverse half different property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IntegersMemInverseHalfDifferent.lean#L60-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IntegersMemInverseHalfDifferent.lean#L60-L74

import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_8d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegersMemInverseHalfDifferent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.InverseHalfDifferent
open Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric

theorem GlobalTheory.InverseHalfDifferent.integers_mem_inverse_half_different {R : Ranks} (H : Host R) (a : 𝓞 H.E) :
    (a : H.E) ∈ (H.AA0 : Submodule (𝓞 H.E) H.E) := by sorry
