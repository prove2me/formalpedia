-- Prove2me | solution 1 for Nikodym.LowerBound.hilbert_gap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:34:25.793256+00:00
-- url     : https://prove2.me/submissions/00d87f99-3b77-4ba3-8375-00c7d03b9018

import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Definitions.hex_ef.hex_31.Def_Nikodym_LowerBound_Arithmetic_BinomialGap
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_b0.hex_0b.Def_Nikodym_LowerBound_Hilbert_Gap
import Theorems.hex_1a.hex_48.Thm_Nikodym_LowerBound_hilbert_gap_aux
import Theorems.hex_c4.hex_10.Thm_Nikodym_LowerBound_choose_T_le
import Theorems.hex_59.hex_3e.Thm_Nikodym_LowerBound_quotDim_le


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (H : AlgebraInterface K d) {I : Ideal (MvPolynomial (Fin d) K)}
    (hI : I.IsPrime) (hd : 2 ≤ d) (hk : 1 ≤ quotDim I) {q r : ℕ} (hq : 2 ≤ q)
    (hr : 8 * d ^ 2 ≤ r) (hrq : r ≤ q) :
    r * hilbert I (q * (r - 1) + d * (q - 1)) ≤
      r * hilbert I (r * (q - 1) - 1) +
        4 * d ^ 2 * (degree I * q ^ quotDim I) * (r + quotDim I - 1).choose (quotDim I) := by
  have h1 := hilbert_gap_aux I hd hq hr hrq
  have hA08 := H.hilbert_le_degree_mul_choose I hI (r * (q - 1) - 1)
  have hC02 := choose_T_le hd hq hr hrq hk (quotDim_le I)
  set T := r * (q - 1) - 1
  set U := q * (r - 1) + d * (q - 1)
  set k := quotDim I
  set Δ := degree I
  have h2 : hilbert I T ≤ Δ * q ^ k * (r + k - 1).choose k :=
    calc hilbert I T ≤ Δ * (T + k).choose k := hA08
      _ ≤ Δ * (q ^ k * (r + k - 1).choose k) := Nat.mul_le_mul_left _ hC02
      _ = Δ * q ^ k * (r + k - 1).choose k := by ring
  calc r * hilbert I U ≤ r * hilbert I T + 4 * d ^ 2 * hilbert I T := h1
    _ ≤ r * hilbert I T + 4 * d ^ 2 * (Δ * q ^ k * (r + k - 1).choose k) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _
    _ = r * hilbert I T + 4 * d ^ 2 * (Δ * q ^ k) * (r + k - 1).choose k := by ring
end Nikodym.LowerBound
