-- Prove2me | Theorems.hex_40.hex_c0.Thm_Panoptic_candidato_le_pq
-- name    : Panoptic.candidato_le_pq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:06:10.689208+00:00
-- url     : https://prove2.me/theorems/40c0e6bb-a2a1-5719-b02a-18b5b293761b
-- title:
--   Panoptic: candidato le pq
-- statement:
--   Y el recíproco, que es el que de verdad usamos: por debajo del umbral el
--   candidato **baja** la nota, así que rechazarlo no es prudencia, es aritmética.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticCandidato.lean#L73-L77
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticCandidato.lean#L73-L77

import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_02.hex_2b.Def_PanopticCandidato
set_option autoImplicit true
open Panoptic

theorem Panoptic.candidato_le_pq (s p j : ℝ) (n fp fn : ℕ) (hd : 0 < den n fp fn)
    (h : p * j ≤ pq s n fp fn / 2) : pqCandidato s p j n fp fn ≤ pq s n fp fn := by sorry
