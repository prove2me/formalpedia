-- Prove2me | Theorems.hex_3d.hex_f7.Thm_LateralTheory_EtaleFoundations_ChainsBasicPf_chains_map_f
-- name    : LateralTheory.EtaleFoundations.ChainsBasicPf.chains_map_f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:47:51.922397+00:00
-- url     : https://prove2.me/theorems/3df7486e-3be4-5b1a-bf1e-df387cebb5a9
-- title:
--   Chains Basic Pf: chains map f
-- statement:
--   The Chains Basic Pf construction uses the chains map f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialChainsBasicPropertiesHold.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialChainsBasicPropertiesHold.lean#L13-L16

import Definitions.hex_f2.hex_29.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialChainsFreeDescription
import Definitions.hex_0d.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialChainsBasicPropertiesHold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.ChainsBasicPf
variable (R : Type) [CommRing R]

theorem LateralTheory.EtaleFoundations.ChainsBasicPf.chains_map_f {E E' : Spc} (f : E ⟶ E') (p : ℕ) :
    ((chains R).map f).f (-(p : ℤ)) =
      (chainsXIso R E p).hom ≫ (free R).map (f.app (op (SimplexCategory.mk p))) ≫ (chainsXIso R E' p).inv := by sorry
