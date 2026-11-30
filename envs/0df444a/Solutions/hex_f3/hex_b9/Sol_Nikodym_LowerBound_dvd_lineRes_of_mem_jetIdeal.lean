-- Prove2me | solution 1 for Nikodym.LowerBound.dvd_lineRes_of_mem_jetIdeal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:52:22.330125+00:00
-- url     : https://prove2.me/submissions/67a0d3b6-216d-4c75-9f5a-96e3eca5029f

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_38.hex_68.Def_Nikodym_LowerBound_Lines_Jets
import Theorems.hex_02.hex_b1.Thm_Nikodym_LowerBound_map_pointIdeal_pow_le

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (b v : Fin d → K) (a : K)
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : I ≤ lineIdeal b v)
    {g : MvPolynomial (Fin d) K} (r : ℕ) (hg : g ∈ jetIdeal I (b + a • v) r) :
    (Polynomial.X - Polynomial.C a) ^ r ∣ lineRes b v g := by
  have hmap :
      (jetIdeal I (b + a • v) r).map
          (lineRes b v : MvPolynomial (Fin d) K →+* Polynomial K) ≤
        Ideal.span {Polynomial.X - Polynomial.C a} ^ r := by
    rw [jetIdeal, Ideal.map_sup]
    have hbot :
        I.map (lineRes b v : MvPolynomial (Fin d) K →+* Polynomial K) = ⊥ := by
      rw [eq_bot_iff, Ideal.map_le_iff_le_comap, ← RingHom.ker_eq_comap_bot]
      exact hI
    rw [hbot, bot_sup_eq]
    exact map_pointIdeal_pow_le b v a r
  have hmem :
      lineRes b v g ∈ Ideal.span {Polynomial.X - Polynomial.C a} ^ r :=
    hmap (Ideal.mem_map_of_mem _ hg)
  rw [Ideal.span_singleton_pow] at hmem
  exact Ideal.mem_span_singleton.mp hmem
end Nikodym.LowerBound
