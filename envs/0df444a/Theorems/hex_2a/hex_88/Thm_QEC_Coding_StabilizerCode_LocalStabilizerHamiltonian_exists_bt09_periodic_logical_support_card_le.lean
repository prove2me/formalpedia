-- Prove2me | Theorems.hex_2a.hex_88.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_exists_bt09_periodic_logical_support_card_le
-- name    : QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.exists_bt09_periodic_logical_support_card_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T10:37:54.250255+00:00
-- url     : https://prove2.me/theorems/2a8895c5-b03b-4804-a9d9-cdd9655c5a0a
-- title:
--   Local Stabilizer Hamiltonian: exists bt09 periodic logical support card le
-- statement:
--   Explicit periodic-boundary linear-support form of the BT09 proposition.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/TwoDimensional/AlternatingStripDistance.lean#L1486-L1509
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/TwoDimensional/AlternatingStripDistance.lean#L1486-L1509

import Definitions.hex_eb.hex_db.Def_QEC_Coding_Stabilizer_Cleaning
import Definitions.hex_ef.hex_ef.Def_QEC_Bounds_GeometricLocalityTradeoff_Model
import Definitions.hex_ee.hex_99.Def_QEC_Coding_Stabilizer_TwoDimensional_AlternatingStripDistance
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Coding
open QEC.Coding.StabilizerCode
open QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian
open PauliSymplectic

theorem QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.exists_bt09_periodic_logical_support_card_le
    {L r : Nat} {κ : Type*} [Fintype κ]
    (H : LocalStabilizerHamiltonian
      (ι := StripGeometry.Site L) (κ := κ))
    (hr : 2 ≤ r) (hL : 2 * (r - 1) ^ 2 ≤ L)
    (hLocal : StripGeometry.HasPeriodicIntervalGeneratorSupport H r)
    (P : Binary (StripGeometry.Site L))
    (hPNormalizer : H.code.1.InBinaryNormalizer P)
    (hPNontrivial : ¬ H.code.1.InGeneratedGroupUpToSign P) :
    ∃ Q : Binary (StripGeometry.Site L),
      H.code.1.InBinaryNormalizer Q ∧
      ¬ H.code.1.InGeneratedGroupUpToSign Q ∧
      (support Q).card ≤ r * L := by sorry
