-- Prove2me | solution 1 for FD1D.BellmanCertificate.eval3_nonnegative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:17:45.554087+00:00
-- url     : https://prove2.me/submissions/30c89592-5582-4829-8b0c-2ebc5cfe6bd2

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Theorems.hex_16.hex_ab.Thm_FD1D_BellmanCertificate_DPoly_eval_nonnegative_of_all
import Theorems.hex_a1.hex_0b.Thm_FD1D_BellmanCertificate_eval2_nonnegative

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
namespace FD1D.BellmanCertificate
theorem _root_.solution
    {p : Poly3} (hp : allNonnegative3 p = true)
    {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) :
    0 ≤ eval3 p u v z := by
  apply DPoly.eval_nonnegative_of_all
    allNonnegative2 (fun q => eval2 q v z) ?_ hu p hp
  intro q hq
  exact eval2_nonnegative hq hv hz
end FD1D.BellmanCertificate
