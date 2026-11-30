-- Prove2me | Theorems.hex_47.hex_ba.Thm_QEC_Coding_BDL26TwoSectorBadProjector_commute_XZ
-- name    : QEC.Coding.BDL26TwoSectorBadProjector.commute_XZ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T14:22:08.277457+00:00
-- url     : https://prove2.me/theorems/47ba392c-e25f-4dbb-b707-b9e64dcb7cc2
-- title:
--   BDL26 Two Sector Bad Projector: commute XZ
-- statement:
--   The BDL26 Two Sector Bad Projector construction uses the commute XZ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/TwoSectorBadProjector.lean#L89-L91
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/TwoSectorBadProjector.lean#L89-L91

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

theorem QEC.Coding.BDL26TwoSectorBadProjector.commute_XZ (BX : Finset (XImage S n)) (BZ : Finset (ZImage S n)) :
    Commute (PX S n BX) (PZ S n BZ) := by sorry
