-- Prove2me | Theorems.hex_2b.hex_c4.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_StripGeometry_rowMajorExactPath_stateAt_vector
-- name    : QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.rowMajorExactPath_stateAt_vector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T12:15:10.75683+00:00
-- url     : https://prove2.me/theorems/2bc4bb1b-069a-4bba-a026-3e25f9d3f384
-- title:
--   Strip Geometry: row Major Exact Path state At vector
-- statement:
--   The Strip Geometry construction uses the row Major Exact Path state At vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/TwoDimensional/StripLogicalPath.lean#L404-L412
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/TwoDimensional/StripLogicalPath.lean#L404-L412

import Definitions.hex_ee.hex_99.Def_QEC_Coding_Stabilizer_TwoDimensional_AlternatingStripDistance
import Definitions.hex_16.hex_5e.Def_QEC_Coding_Stabilizer_SupportEnergyBounds
import Definitions.hex_da.hex_8d.Def_QEC_Coding_Stabilizer_TwoDimensional_StripLogicalPath
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Coding
open PauliSymplectic
open scoped Classical
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
open QEC.Coding.StabilizerCode QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry

theorem QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.StripGeometry.rowMajorExactPath_stateAt_vector
    {L n : Nat} (Q : Binary (Site L)) (hn : n ≤ L * L) :
    ((rowMajorExactPath Q).stateAt n).vector =
      (Locality.restrictBinaryTo (rowMajorPrefix L n) Q).vector := by sorry
