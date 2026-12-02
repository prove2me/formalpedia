-- Prove2me | Theorems.hex_18.hex_74.Thm_LateralTheory_E_IntClosPf_intMul
-- name    : LateralTheory.E.IntClosPf.intMul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:41:09.773251+00:00
-- url     : https://prove2.me/theorems/18740b88-da5a-51a8-b568-30e933ea687e
-- title:
--   Int Clos Pf: int Mul
-- statement:
--   The Int Clos Pf construction uses the int Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntClosPf.lean#L8-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntClosPf.lean#L8-L36

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_ee.hex_22.Def_Development_EtaleCohomology_EtaleSheaves_IntClosPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.IntClosPf

theorem LateralTheory.E.IntClosPf.intMul {A C : Type} [CommRing A] [CommRing C] [IsDomain C] [Algebra A C] (z : C) (p : Polynomial A)
    (hp : ∃ n, algebraMap A C (p.coeff n) ≠ 0) (hz : Polynomial.aeval z p = 0) :
    ∃ a : A, algebraMap A C a ≠ 0 ∧ IsIntegral A (algebraMap A C a * z) := by sorry
