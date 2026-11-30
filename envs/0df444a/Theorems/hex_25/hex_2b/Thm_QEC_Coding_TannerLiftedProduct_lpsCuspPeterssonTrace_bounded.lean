-- Prove2me | Theorems.hex_25.hex_2b.Thm_QEC_Coding_TannerLiftedProduct_lpsCuspPeterssonTrace_bounded
-- name    : QEC.Coding.TannerLiftedProduct.lpsCuspPeterssonTrace_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T09:21:15.74666+00:00
-- url     : https://prove2.me/theorems/252bb850-757f-4e0f-9338-efb146457ffb
-- title:
--   Tanner Lifted Product: lps Cusp Petersson Trace bounded
-- statement:
--   The actual coset trace is uniformly bounded by the genuine all-cusp bounds.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSCuspPeterssonTrace.lean#L92-L106
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSCuspPeterssonTrace.lean#L92-L106

import Definitions.hex_0c.hex_c3.Def_QEC_Coding_ExpanderCodes_LPSPeterssonMeasure
import Mathlib.Data.Finset.Lattice.Fold
import Definitions.hex_02.hex_3d.Def_QEC_Coding_ExpanderCodes_LPSCuspPeterssonTrace
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex MeasureTheory Set UpperHalfPlane Filter Asymptotics Topology
open scoped MatrixGroups UpperHalfPlane ModularForm Modular NNReal ComplexConjugate
noncomputable section

theorem QEC.Coding.TannerLiftedProduct.lpsCuspPeterssonTrace_bounded (N : ℕ) [NeZero N]
    (f g : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) :
    ∃C,∀τ,‖lpsCuspPeterssonTrace N f g τ‖≤C := by sorry
