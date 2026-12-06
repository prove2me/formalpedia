-- Prove2me | Theorems.hex_44.hex_8d.Thm_HKOT23_dyadic_power_readout_maximum
-- name    : HKOT23.dyadic_power_readout_maximum
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-04T17:34:17.832659+00:00
-- url     : https://prove2.me/theorems/448db6c5-6cf0-54bd-adb7-57544184044f
-- title:
--   Exact dyadic readout of the maximizing powered tomography column
-- statement:
--   Suppose the real and imaginary words encode the corresponding Gaussian-integer entries of the selected column of a matrix power, with the binary point shifted by the power times the input scale. Then the complex decoder exactly returns that column of the dyadic operator power. Maximization of the unsigned integer sum of squared entries also certifies maximal Euclidean column norm.
-- source:
--   HKOT23 finite arithmetic for the coherent tomography in Krivcenko, Nguyen and de Wolf, Theorems 5.6 and 5.8.

import Mathlib
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Definitions.hex_00.hex_ae.Def_Section5Verified_Section5PowerColumnRecovery

set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Matrix ContinuousLinearMap InnerProductSpace

theorem HKOT23.dyadic_power_readout_maximum
    {b m : ℕ} (P : HKOT23.PureTomography b m)
    (z : Qubits (P.seedBits+m*b+P.workspace))
    (B : Section5IntegerMatrix (2^b)) (q t : ℕ) (j : Fin (2^b))
    (hf : P.fractionalBits = q*t)
    (hr : ∀ i, readFp (P.realWires ((bitsEquivFin b).symm i)) P.fractionalBits z =
      ((B.power t).re i j:ℝ)/(2:ℝ)^P.fractionalBits)
    (hi : ∀ i, readFp (P.imagWires ((bitsEquivFin b).symm i)) P.fractionalBits z =
      ((B.power t).im i j:ℝ)/(2:ℝ)^P.fractionalBits)
    (hmax : ∀ i, (B.power t).columnScore i ≤ (B.power t).columnScore j) :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitsEquivFin b)) (P.rawEstimate z) =
      (B.dyadicOperator q^t) (section5_coordinate_ket j) ∧
    ∀ i, ‖(B.dyadicOperator q^t) (section5_coordinate_ket i)‖ ≤
      ‖(B.dyadicOperator q^t) (section5_coordinate_ket j)‖ := by sorry
