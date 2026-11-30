-- Prove2me | Theorems.hex_26.hex_4e.Thm_LateralTheory_E_LeafTw0LocGenPfA_res_root
-- name    : LateralTheory.E.LeafTw0LocGenPfA.res_root
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:39:33.001835+00:00
-- url     : https://prove2.me/theorems/264e5820-23f2-4df1-9944-c9b08b726185
-- title:
--   Leaf Tw0 Loc Gen Pf A: res root
-- statement:
--   The Leaf Tw0 Loc Gen Pf A construction uses the res root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PowQEqOne.lean#L34-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PowQEqOne.lean#L34-L41

import Definitions.hex_d8.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0LocSplitOf
import Definitions.hex_b5.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_PowQEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafTw0LocGenPfA

theorem LateralTheory.E.LeafTw0LocGenPfA.res_root {q : ℕ} {B : Type} [CommRing B] [IsLocalRing B] (z : B)
    (hz : Polynomial.aeval z (Polynomial.cyclotomic q ℤ) = 0) :
    Polynomial.IsRoot (Polynomial.cyclotomic q (IsLocalRing.ResidueField B)) (IsLocalRing.residue B z) := by sorry
