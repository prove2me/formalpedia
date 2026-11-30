-- Prove2me | Theorems.hex_1e.hex_da.Thm_LateralTheory_EtaleFoundations_MvFree_biprod_ext_el
-- name    : LateralTheory.EtaleFoundations.MvFree.biprod_ext_el
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:30:02.010415+00:00
-- url     : https://prove2.me/theorems/1eda3f23-e5c3-5183-824b-373714f5a746
-- title:
--   Mv Free: biprod ext el
-- statement:
--   The Mv Free construction uses the biprod ext el property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleFreePresheafMayerVietorisShortExactHolds.lean#L74-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleFreePresheafMayerVietorisShortExactHolds.lean#L74-L84

import Definitions.hex_5a.hex_6a.Def_Development_EtaleCohomology_TateTwists_EtaleChainsMayerVietorisShortExactOfFree
import Definitions.hex_26.hex_52.Def_Development_EtaleCohomology_TateTwists_EtaleFreePresheafMayerVietorisShortExactHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.MvFree

theorem LateralTheory.EtaleFoundations.MvFree.biprod_ext_el {S : Type*} [Ring S] {A B : ModuleCat.{1} S} (z z' : ↑(A ⊞ B))
    (h1 : (biprod.fst : A ⊞ B ⟶ A) z = (biprod.fst : A ⊞ B ⟶ A) z')
    (h2 : (biprod.snd : A ⊞ B ⟶ B) z = (biprod.snd : A ⊞ B ⟶ B) z') :
    z = z' := by sorry
