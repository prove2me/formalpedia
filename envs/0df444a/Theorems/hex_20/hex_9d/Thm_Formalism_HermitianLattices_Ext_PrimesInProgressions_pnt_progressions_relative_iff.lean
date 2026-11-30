-- Prove2me | Theorems.hex_20.hex_9d.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_pnt_progressions_relative_iff
-- name    : Formalism.HermitianLattices.Ext.PrimesInProgressions.pnt_progressions_relative_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:11:28.309549+00:00
-- url     : https://prove2.me/theorems/209d05e1-2afa-42cd-bf14-e47cf6796bac
-- title:
--   Primes In Progressions: pnt progressions relative iff
-- statement:
--   The Primes In Progressions construction uses the pnt progressions relative iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/GenusMeanAsymptotics/JacobiCharacterSums/PNTBridge.lean#L7-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/GenusMeanAsymptotics/JacobiCharacterSums/PNTBridge.lean#L7-L7

import Definitions.hex_87.hex_d7.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTFinal
import Definitions.hex_8c.hex_41.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_MSqFinal
import Definitions.hex_c1.hex_40.Def_Formalism_GL3MeanSquares_PrimePairOfPrimeNumberTheoremInProgressions
import Definitions.hex_00.hex_93.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.PrimesInProgressions

theorem Formalism.HermitianLattices.Ext.PrimesInProgressions.pnt_progressions_relative_iff : Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds.PNTAPRelW ↔ Formalism.HermitianLattices.PrimeNumberTheoremConsequences.PNTAPRelW := by sorry
