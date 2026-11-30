-- Prove2me | Theorems.hex_2d.hex_fd.Thm_LateralTheory_E_MulPf_secRes
-- name    : LateralTheory.E.MulPf.secRes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:25:46.912268+00:00
-- url     : https://prove2.me/theorems/2dfd3e55-480c-5304-932a-31c093b5230f
-- title:
--   Mul Pf: sec Res
-- statement:
--   The Mul Pf construction uses the sec Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UliftSmulEq.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UliftSmulEq.lean#L44-L49

import Definitions.hex_4e.hex_8a.Def_Development_EtaleCohomology_EtaleSheaves_TwTrivPf
import Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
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
open LateralTheory LateralTheory.E LateralTheory.E.MulPf

theorem LateralTheory.E.MulPf.secRes {q : ℕ} {j : ℤ} {V U : Scheme.{0}} (g : V ⟶ U) (v : (twF q j).obj Γ(U, ⊤)) :
    Sec.res g (ofRings.sec (twF q j) U v) = ofRings.sec (twF q j) V (((twF q j).map g.appTop).hom v) := by sorry
