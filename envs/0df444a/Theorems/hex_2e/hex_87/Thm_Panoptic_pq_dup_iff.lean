-- Prove2me | Theorems.hex_2e.hex_87.Thm_Panoptic_pq_dup_iff
-- name    : Panoptic.pq_dup_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:03:01.746181+00:00
-- url     : https://prove2.me/theorems/2e879f75-9e69-5769-bf15-8db2de2c77f6
-- title:
--   Panoptic: pq dup iff
-- statement:
--   **Duplicar sube la nota exactamente cuando el duplicado supera al PQ.**
--
--   Añadir una predicción que empareja con una verdad ya emparejada, con IoU `v`,
--   suma `v` al numerador y `1` al denominador (un TP más), y no crea ningún falso
--   positivo, porque el evaluador acumula todos los pares por encima del umbral.
--   El PQ resultante es mayor si y solo si `v` es mayor que el PQ de partida.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticDuplicados.lean#L57-L66
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticDuplicados.lean#L57-L66

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
set_option autoImplicit true
open Panoptic

theorem Panoptic.pq_dup_iff (s v : ℝ) (n fp fn : ℕ) (hd : 0 < den n fp fn) :
    pq s n fp fn < pq (s + v) (n + 1) fp fn ↔ pq s n fp fn < v := by sorry
