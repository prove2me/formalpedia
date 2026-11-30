-- Prove2me | Theorems.hex_3c.hex_b6.Thm_QEC_Coding_BDL26TwoSectorBadProjector_gibbs_commute_bad
-- name    : QEC.Coding.BDL26TwoSectorBadProjector.gibbs_commute_bad
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T03:22:32.874086+00:00
-- url     : https://prove2.me/theorems/3cb60e09-9c82-4d6f-81c1-f72b3f078c07
-- title:
--   BDL26 Two Sector Bad Projector: gibbs commute bad
-- statement:
--   The BDL26 Two Sector Bad Projector construction uses the gibbs commute bad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/TwoSectorBadProjector.lean#L112-L114
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/TwoSectorBadProjector.lean#L112-L114

import Definitions.hex_b5.hex_03.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_Gibbs
import Definitions.hex_ec.hex_8c.Def_QEC_Coding_CSS_GibbsSyndrome_Selection
import Definitions.hex_ff.hex_8e.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_TwoSectorBadProjector
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26TwoSectorBadProjector
open Classical Semantics BDL26FiniteTannerSquare BDL26CSSHamiltonian
open scoped BigOperators
variable (S : OddScale) (n : Nat)
attribute [local instance] QEC.Coding.BDL26TwoSectorBadProjector._p2m_local_instance_06cc962c0b_24
attribute [local instance] QEC.Coding.BDL26TwoSectorBadProjector._p2m_local_instance_06cc962c0b_25

theorem QEC.Coding.BDL26TwoSectorBadProjector.gibbs_commute_bad (β : ℝ) (BX : Finset (XImage S n)) (BZ : Finset (ZImage S n)) :
    Commute (gibbs S n β).toOperator (1 - Pjoint S n BX BZ) := by sorry
