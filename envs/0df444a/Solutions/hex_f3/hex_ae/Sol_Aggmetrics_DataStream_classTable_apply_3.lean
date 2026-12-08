-- Prove2me | solution 3 for Aggmetrics.DataStream.classTable_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:43:23.749484+00:00
-- url     : https://prove2.me/submissions/585c2c58-af98-44fe-b8ce-75f465498902

import Definitions.hex_4d.hex_e4.Def_Aggmetrics_Basic
import Definitions.hex_54.hex_8e.Def_Aggmetrics_DataStreamTemporal
set_option autoImplicit true
open Finset Matrix
open Aggmetrics Aggmetrics.DataStream
theorem solution {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) (r s : Fin 2) :
    classTable C j r s = ∑ b, (∑ a, sel j r a * C a b) * sel j s b := by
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
  | (try unfold classTable; try unfold sel; first | rfl | simp_all | ring | omega | grind | aesop)
