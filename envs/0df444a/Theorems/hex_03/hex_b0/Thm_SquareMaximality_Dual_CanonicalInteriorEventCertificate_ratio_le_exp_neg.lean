-- Prove2me | Theorems.hex_03.hex_b0.Thm_SquareMaximality_Dual_CanonicalInteriorEventCertificate_ratio_le_exp_neg
-- name    : SquareMaximality.Dual.CanonicalInteriorEventCertificate.ratio_le_exp_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:33:57.572592+00:00
-- url     : https://prove2.me/theorems/03b045c3-a89d-5b22-ad6b-44e10885dbfe
-- title:
--   Canonical Interior Event Certificate: ratio le exp neg
-- statement:
--   Incompatibility and exponential multiplicity give the desired
--   exponential probability bound.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/InteriorFactor.lean#L72-L106
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/InteriorFactor.lean#L72-L106

import Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
import Definitions.hex_b7.hex_1f.Def_SquareMaximality_Multigraph_Incompatible
import Definitions.hex_de.hex_ff.Def_SquareMaximality_Dual_InteriorFactor
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open SquareMaximality.Dual.CanonicalInteriorEventCertificate
variable {κ : ℝ} {A : Finset Point} {R S : ℕ}
variable {i : Fin (Boundary.canonicalInteriorCount R S A)}

theorem SquareMaximality.Dual.CanonicalInteriorEventCertificate.ratio_le_exp_neg
    (d : CanonicalInteriorEventCertificate κ A R S i) :
    (tau (rectangle 0 0 (R + 1) (S + 1) \
        Boundary.canonicalInterior R S A i) : ℝ) /
      (tauRect (R + 1) (S + 1) : ℝ) ≤
        Real.exp (-κ * (Boundary.canonicalInterior R S A i).card) := by sorry
