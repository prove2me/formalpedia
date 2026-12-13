-- Prove2me | solution 2 for FD1D.BellmanCertificate.DPoly.eval_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:24:41.077952+00:00
-- url     : https://prove2.me/submissions/3fd4c5d0-1ffa-479a-a36e-12485c4cd8b6

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
open FD1D.BellmanCertificate.DPoly
theorem solution [Zero R] [CommRing S]
    (f : R → S) (x : S) :
    eval f x (0 : DPoly R) = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold DPoly; first | rfl | simp_all | ring | omega | grind | aesop)
