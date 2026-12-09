-- Prove2me | Theorems.hex_02.hex_24.Thm_GlobalTheory_HolArc_isAlgebraic_of_etale
-- name    : GlobalTheory.HolArc.isAlgebraic_of_etale
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T17:45:37.512521+00:00
-- url     : https://prove2.me/theorems/02245315-0fff-5dd8-8204-68e7a8c4db15
-- title:
--   Hol Arc: is Algebraic of etale
-- statement:
--   The Hol Arc construction uses the is Algebraic of etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicArcSmoothAlgebraNonvanishing.lean#L7-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicArcSmoothAlgebraNonvanishing.lean#L7-L23

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_c4.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsHolomorphicFamily
import Definitions.hex_2f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicArcSmoothAlgebraNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HolArc

theorem GlobalTheory.HolArc.isAlgebraic_of_etale (S R : Type) [CommRing S] [IsDomain S] [CommRing R] [IsDomain R]
    [Algebra S R] [Algebra.Etale S R] [FaithfulSMul S R] : Algebra.IsAlgebraic S R := by sorry
