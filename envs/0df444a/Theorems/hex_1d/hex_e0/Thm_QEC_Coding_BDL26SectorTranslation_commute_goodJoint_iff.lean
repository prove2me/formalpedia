-- Prove2me | Theorems.hex_1d.hex_e0.Thm_QEC_Coding_BDL26SectorTranslation_commute_goodJoint_iff
-- name    : QEC.Coding.BDL26SectorTranslation.commute_goodJoint_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T17:46:30.214696+00:00
-- url     : https://prove2.me/theorems/1de04b71-dbe8-40a4-9142-6549ba490e3a
-- title:
--   BDL26 Sector Translation: commute good Joint iff
-- statement:
--   Existing two-sector good selection, without a claim of decoder invariance.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/SectorTranslation.lean#L204-L209
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/SectorTranslation.lean#L204-L209

import Definitions.hex_c7.hex_97.Def_QEC_Coding_CSS_GibbsSyndrome_Translation
import Definitions.hex_ff.hex_8e.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_TwoSectorBadProjector
import Definitions.hex_32.hex_07.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDimension
import Definitions.hex_e3.hex_e5.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_DaviesLocality
import Definitions.hex_99.hex_d9.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_SectorTranslation
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26SectorTranslation
open Classical Semantics PauliSymplectic BDL26FiniteTannerSquare
open BDL26CSSHamiltonian BDL26CSSDaviesLocality BDL26TwoSectorBadProjector
open scoped BigOperators
variable (S : OddScale) (n : Nat)
attribute [local instance] QEC.Coding.BDL26SectorTranslation._p2m_local_instance_8726da3c88_19
attribute [local instance] QEC.Coding.BDL26SectorTranslation._p2m_local_instance_8726da3c88_20

theorem QEC.Coding.BDL26SectorTranslation.commute_goodJoint_iff (q : Physical S n) (a : CSSDaviesLocality.Axis)
    (BX : Finset (XImage S n)) (BZ : Finset (ZImage S n)) :
    Commute (coupling S n q a) (Pjoint S n BX BZ) ↔
      BXᶜ = ∅ ∨ BZᶜ = ∅ ∨
        (translatedX S n q a BXᶜ = BXᶜ ∧ translatedZ S n q a BZᶜ = BZᶜ) := by sorry
