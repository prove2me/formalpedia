-- Prove2me | Theorems.hex_08.hex_87.Thm_Formalism_InvariantFactorPaths_L4_free_le_ycond
-- name    : Formalism.InvariantFactorPaths.L4.free_le_ycond
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:40:26.996656+00:00
-- url     : https://prove2.me/theorems/08876634-b34e-44d3-b468-19ecf7aa6e0a
-- title:
--   L4: free le ycond
-- statement:
--   The L4 construction uses the free le ycond property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/FockResolutionOnto/FockMonomialProofs/ResInto.lean#L302-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/FockResolutionOnto/FockMonomialProofs/ResInto.lean#L302-L321

import Definitions.hex_98.hex_4d.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_StatementC
import Definitions.hex_39.hex_f1.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_FirstWeightLeOfSupport
import Definitions.hex_c5.hex_1f.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_ResInto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.L4
open Formalism.GM Formalism.GM.M Formalism.GM.TM Formalism.GM.MeanGammaLemmas Formalism.CountingSumsFrames MvPolynomial Finset
variable {p : ℕ} [Fact p.Prime] {K r : ℕ}

theorem Formalism.InvariantFactorPaths.L4.free_le_ycond [NeZero r] (LL : Letters (K + 1)) (hv : LL.vec (Fin.last K) = true) (Mt : WithTop ℤ) :
    YCond p LL (K + 1) Mt ⊓ FreeLast p K r ≤ YCond p LL K Mt := by sorry
