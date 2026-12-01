-- Prove2me | Theorems.hex_31.hex_de.Thm_Panoptic_empareja_a_lo_sumo_una
-- name    : Panoptic.empareja_a_lo_sumo_una
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:03:20.350336+00:00
-- url     : https://prove2.me/theorems/31de9de0-c0b0-5aaf-99e0-e836f1e54bf5
-- title:
--   Panoptic: empareja a lo sumo una
-- statement:
--   **Una predicción empareja con como mucho una anotación.**
--
--   Si las anotaciones son disjuntas —lo son: son instancias distintas de la misma
--   imagen— ninguna predicción puede superar el umbral con dos a la vez. Es la razón
--   de que el evaluador pueda acumular pares sin ambigüedad por ese lado.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticTecho.lean#L64-L76
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticTecho.lean#L64-L76

import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_6c.hex_c1.Def_PanopticTecho
set_option autoImplicit true
open Panoptic
open Finset
variable {α : Type*} [DecidableEq α]

theorem Panoptic.empareja_a_lo_sumo_una (P A B : Finset α) (hAB : Disjoint A B)
    (hA : (1 : ℝ) / 2 < iou P A) (hB : (1 : ℝ) / 2 < iou P B) : False := by sorry
