-- Prove2me | Theorems.hex_3b.hex_e8.Thm_LateralTheory_E_SpreadingOutQuasiFiniteness_incl_toK
-- name    : LateralTheory.E.SpreadingOutQuasiFiniteness.incl_toK
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:09:38.783556+00:00
-- url     : https://prove2.me/theorems/3be8b5cf-a003-585b-a252-20f7ab92b324
-- title:
--   Spreading Out Quasi Finiteness: incl to K
-- statement:
--   The Spreading Out Quasi Finiteness construction uses the incl to K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpreadingOutQuasiFiniteness.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpreadingOutQuasiFiniteness.lean#L49-L51

import Definitions.hex_24.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_LeafReducedSmooth
import Definitions.hex_c8.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadProperPf
import Definitions.hex_d6.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutQuasiFiniteness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut
open LateralTheory LateralTheory.E LateralTheory.E.SpreadingOutQuasiFiniteness

theorem LateralTheory.E.SpreadingOutQuasiFiniteness.incl_toK {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {R R' : Subalgebra k Ω} (hR : R ≤ R') :
    incl hR ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) = Spec.map (CommRingCat.ofHom (algebraMap k R')) := by sorry
