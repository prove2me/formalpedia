-- Prove2me | solution 2 for OAI.SevenEighths.CharacterTransport.pullback_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:08.173648+00:00
-- url     : https://prove2.me/submissions/95e3d727-1bfd-4ad6-953f-e0d4a0600a8c

import Mathlib
import Definitions.hex_62.hex_98.Def_OAI_NumberTheory_DirichletL_FiniteConductor
import Definitions.hex_68.hex_cd.Def_OAI_NumberTheory_DirichletL_CharacterTransport
set_option autoImplicit false
open OAI
open OAI.SevenEighths OAI.SevenEighths.CharacterTransport
open SevenEighths.FiniteFourier
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]
theorem solution (e : R ≃+* S) (χ : MulChar S ℂ) (x : R) :
    pullback e χ x = χ (e x) := by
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
  | (try unfold pullback; first | rfl | simp_all | ring | omega | grind | aesop)
