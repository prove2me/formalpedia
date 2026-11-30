-- Prove2me | Theorems.hex_05.hex_c6.Thm_LateralTheory_E_LeafRepVanishPf_chains_mono
-- name    : LateralTheory.E.LeafRepVanishPf.chains_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:51:05.464395+00:00
-- url     : https://prove2.me/theorems/05c61764-79b3-5f8c-9381-a572225952ea
-- title:
--   Leaf Rep Vanish Pf: chains mono
-- statement:
--   The Leaf Rep Vanish Pf construction uses the chains mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRepVanishPf.lean#L46-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRepVanishPf.lean#L46-L55

import Definitions.hex_88.hex_75.Def_Development_EtaleCohomology_EtaleSheaves_LeafSupport
import Definitions.hex_51.hex_02.Def_Development_EtaleCohomology_EtaleSheaves_LeafRepVanishPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafRepVanishPf
variable (R : Type) [CommRing R]

theorem LateralTheory.E.LeafRepVanishPf.chains_mono {U E : Spc} (f : U ⟶ E) [Mono f] (p : ℤ) : Mono (((chains R).map f).f p) := by sorry
