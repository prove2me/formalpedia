-- Prove2me | Theorems.hex_09.hex_78.Thm_P2M_LateralTheory_EtaleFoundations_chainsXIso_nat__014609d43ef3
-- name    : P2M_LateralTheory_EtaleFoundations_chainsXIso_nat__014609d43ef3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:50:28.855134+00:00
-- url     : https://prove2.me/theorems/0978ae1b-eb53-5b08-88a0-45c15c8459cb
-- title:
--   P2 M Lateral Theory Etale Foundations chains XIso nat  014609d43ef3: P2 M Lateral Theory Etale Foundations chains XIso nat  014609d43ef3
-- statement:
--   The P2 M Lateral Theory Etale Foundations chains XIso nat  014609d43ef3 construction uses the P2 M Lateral Theory Etale Foundations chains XIso nat  014609d43ef3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleChainsMayerVietorisShortExactOfFree.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleChainsMayerVietorisShortExactOfFree.lean#L30-L33

import Definitions.hex_46.hex_d3.Def_Development_EtaleCohomology_TateTwists_EtaleMayerVietorisChainsShortExact
import Definitions.hex_5a.hex_6a.Def_Development_EtaleCohomology_TateTwists_EtaleChainsMayerVietorisShortExactOfFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem P2M_LateralTheory_EtaleFoundations_chainsXIso_nat__014609d43ef3 (R : Type) [CommRing R] {E E' : Spc} (φ : E ⟶ E') (p : ℕ) :
    (chainsXIso R E p).inv ≫ ((chains R).map φ).f (-(p : ℤ)) =
      (free R).map (φ.app (op (SimplexCategory.mk p))) ≫ (chainsXIso R E' p).inv := by sorry

alias «LateralTheory».«EtaleFoundations».«chainsXIso_nat'» := P2M_LateralTheory_EtaleFoundations_chainsXIso_nat__014609d43ef3
