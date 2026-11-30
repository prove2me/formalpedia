-- Prove2me | Theorems.hex_2f.hex_98.Thm_P2M_LateralTheory_DivDb_DegPoly__eval_fam_87c356d2dc95
-- name    : P2M_LateralTheory_DivDb_DegPoly__eval_fam_87c356d2dc95
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:50:06.490394+00:00
-- url     : https://prove2.me/theorems/2f981dff-bd58-5ef8-a1bd-0a65066ada5a
-- title:
--   P2 M Lateral Theory Div Db Deg Poly  eval fam 87c356d2dc95: P2 M Lateral Theory Div Db Deg Poly  eval fam 87c356d2dc95
-- statement:
--   The P2 M Lateral Theory Div Db Deg Poly  eval fam 87c356d2dc95 construction uses the P2 M Lateral Theory Div Db Deg Poly  eval fam 87c356d2dc95 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DegPoly2.lean#L110-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DegPoly2.lean#L110-L123

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_20.hex_98.Def_Development_EtaleCohomology_DivisorCycles_DegPoly2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.DegPoly₂

theorem P2M_LateralTheory_DivDb_DegPoly__eval_fam_87c356d2dc95 {C : Type} [Field C] {N n : ℕ} {F : Type} [Field F] [Algebra C F] (x : Mat F N)
    (l : Fin (n+1) → Fin N × Fin N) :
    MvPolynomial.aeval (fun p : Fin N × Fin N => x p.1 p.2)
      ((Matrix.of fun a b : Fin (n+1) => (gen C N ^ (b : ℕ)) (l a).1 (l a).2).det) =
    (Matrix.of fun a b : Fin (n+1) => (x ^ (b : ℕ)) (l a).1 (l a).2).det := by sorry

alias «LateralTheory».«DivDb».«DegPoly₂».«eval_fam» := P2M_LateralTheory_DivDb_DegPoly__eval_fam_87c356d2dc95
