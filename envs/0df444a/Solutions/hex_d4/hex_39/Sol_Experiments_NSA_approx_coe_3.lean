-- Prove2me | solution 3 for Experiments.NSA.approx_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:44:09.029403+00:00
-- url     : https://prove2.me/submissions/3e91b5ba-6a4d-4f94-b1e3-8e13a6fdde0e

import Mathlib
import Definitions.hex_d4.hex_d6.Def_Experiments_Ultrapower
set_option autoImplicit true
open Filter Set
open scoped Topology
noncomputable section
open Experiments Experiments.NSA
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
theorem solution {u v : ℕ → E} :
    (u : Hyp E) ≈ₕ (v : Hyp E) ↔ Tendsto (fun n => u n - v n) (hyperfilter ℕ) (𝓝 0) := by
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
  | (try unfold Hyp; first | rfl | simp_all | ring | omega | grind | aesop)
