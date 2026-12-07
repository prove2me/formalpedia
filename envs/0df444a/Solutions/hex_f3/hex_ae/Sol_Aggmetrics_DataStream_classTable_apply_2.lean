-- Prove2me | solution 2 for Aggmetrics.DataStream.classTable_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:48:56.048489+00:00
-- url     : https://prove2.me/submissions/c0fa157f-b416-4fe7-a566-7a6c75a23c79

import Definitions.hex_4d.hex_e4.Def_Aggmetrics_Basic
import Definitions.hex_54.hex_8e.Def_Aggmetrics_DataStreamTemporal
set_option autoImplicit true
open Finset Matrix
open Aggmetrics Aggmetrics.DataStream
theorem solution {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) (r s : Fin 2) :
    classTable C j r s = ∑ b, (∑ a, sel j r a * C a b) * sel j s b := by 
  rfl
