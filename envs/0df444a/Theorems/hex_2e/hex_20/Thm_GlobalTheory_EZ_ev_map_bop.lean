-- Prove2me | Theorems.hex_2e.hex_20.Thm_GlobalTheory_EZ_ev_map_bop
-- name    : GlobalTheory.EZ.ev_map_bop
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:18:31.314051+00:00
-- url     : https://prove2.me/theorems/2e206b91-6a34-578a-afbe-f16acd3ab4f8
-- title:
--   EZ: ev map bop
-- statement:
--   The EZ construction uses the ev map bop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasTotalBiChains.lean#L93-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasTotalBiChains.lean#L93-L98

import Mathlib
import Definitions.hex_08.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanRangeMulVecLe
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite AlgebraicTopology
open GlobalTheory GlobalTheory.EZ
variable {C : Type*} [Category* C] [Preadditive C]
set_option backward.isDefEq.respectTransparency false

theorem GlobalTheory.EZ.ev_map_bop (Y : SimplicialObject (SimplicialObject C)) {n m p q : ℕ}
    (α : SimplexCategory.mk p ⟶ SimplexCategory.mk n) (β : SimplexCategory.mk q ⟶ SimplexCategory.mk m) :
    (ev Y).map (bop α β) =
      (Y.map α.op).app (op (SimplexCategory.mk m)) ≫ (Y.obj (op (SimplexCategory.mk p))).map β.op := by sorry
