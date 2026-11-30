-- Prove2me | solution 1 for QseriesFormalization.Ch10.prime_BCoeff_four_values_unconditional
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:29:32.868174+00:00
-- url     : https://prove2.me/submissions/8b364f6e-4e02-42a7-adbf-0f345d88b93e

import Definitions.hex_52.hex_3b.Def_QseriesFormalization_Ch10_PrimeSignCoherence
import Definitions.hex_ab.hex_76.Def_QseriesFormalization_Ch10_PrimeIdealInvariant
import Mathlib.Tactic
import Definitions.hex_af.hex_5d.Def_QseriesFormalization_Ch10_PrimeCoefficientTheorem
import Theorems.hex_b4.hex_04.Thm_QseriesFormalization_Ch10_prime_BCoeff_four_values
import Theorems.hex_82.hex_d1.Thm_QseriesFormalization_Ch10_PhiInt_norm_star
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm
import Theorems.hex_4e.hex_9f.Thm_QseriesFormalization_Ch10_exists_geometricSectorCert
import Theorems.hex_da.hex_4b.Thm_QseriesFormalization_Ch10_exists_negNormPrimeGenerator
import Theorems.hex_cf.hex_46.Thm_QseriesFormalization_Ch10_exists_orientedSectorNormalization


set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1) :
    BCoeff ((p - 1) / 10) ∈ ({-2, -1, 1, 2} : Set Int) := by
  rcases exists_negNormPrimeGenerator hp hp10 with ⟨x, hnorm⟩
  rcases exists_geometricSectorCert hp hp10 hnorm with ⟨c⟩
  rcases exists_orientedSectorNormalization hp10 hnorm c with ⟨o⟩
  have hstar_norm : PhiInt.norm (PhiInt.star x) = -(p : Int) := by
    rw [PhiInt.norm_star, hnorm]
  rcases exists_orientedSectorNormalization hp10 hstar_norm c.reflected with
    ⟨ostar⟩
  exact prime_BCoeff_four_values hp hp10 hnorm c o ostar
end QseriesFormalization.Ch10
