-- Prove2me | Theorems.hex_01.hex_18.Thm_LateralTheory_EtaleFoundations_TensUnivPf_part2
-- name    : LateralTheory.EtaleFoundations.TensUnivPf.part2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:34:45.593799+00:00
-- url     : https://prove2.me/theorems/0118c2c6-d815-5dd7-a796-528b9135a91f
-- title:
--   Tens Univ Pf: part2
-- statement:
--   The Tens Univ Pf construction uses the part2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorUniversalPropertyOfDegreewise.lean#L65-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorUniversalPropertyOfDegreewise.lean#L65-L82

import Definitions.hex_8b.hex_83.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairUniversalProperty
import Definitions.hex_17.hex_a9.Def_Development_EtaleCohomology_TateTwists_EtaleTensorUniversalPropertyOfDegreewise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TensUnivPf

theorem LateralTheory.EtaleFoundations.TensUnivPf.part2 {R : Type} [CommRing R] {I J K : Cx R} (τ : Pair I J K) (hτ : τ.IsTensor) :
    I.IsStrictlyGE 0 → J.IsStrictlyGE 0 → K.IsStrictlyGE 0 := by sorry
