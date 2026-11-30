-- Prove2me | solution 1 for IntMul.Kappa.R8.Bit.Oppbank.net0O2_srcS_lt_NR_rec
-- status  : ACCEPTED   (prove)
-- author  : @Ethan Cheung Wang
-- created : 2026-11-15T06:47:45.613048+00:00
-- url     : https://prove2.me/submissions/419374a0-181a-4d44-b2bd-462be796a682

import Definitions.hex_25.hex_41.Def_IntMul_Kappa_R6_Defs4
import Definitions.hex_d1.hex_27.Def_IntMul_Kappa_R8_Data_BitOppbankQHNetRec
import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
open IntMul.Kappa.R8.Bit.Oppbank.NB
open IntMul.Kappa.R8.Bit.Oppbank (NR v)

private theorem srcS_chunk_0 :
    ((List.range 50).map (fun k => 0 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_1 :
    ((List.range 50).map (fun k => 50 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_2 :
    ((List.range 50).map (fun k => 100 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_3 :
    ((List.range 50).map (fun k => 150 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_4 :
    ((List.range 50).map (fun k => 200 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_5 :
    ((List.range 50).map (fun k => 250 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_6 :
    ((List.range 50).map (fun k => 300 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_7 :
    ((List.range 50).map (fun k => 350 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_8 :
    ((List.range 50).map (fun k => 400 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_9 :
    ((List.range 50).map (fun k => 450 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_10 :
    ((List.range 50).map (fun k => 500 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_11 :
    ((List.range 50).map (fun k => 550 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_12 :
    ((List.range 50).map (fun k => 600 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_13 :
    ((List.range 50).map (fun k => 650 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_14 :
    ((List.range 50).map (fun k => 700 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_15 :
    ((List.range 50).map (fun k => 750 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_16 :
    ((List.range 50).map (fun k => 800 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_17 :
    ((List.range 50).map (fun k => 850 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_18 :
    ((List.range 50).map (fun k => 900 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_19 :
    ((List.range 50).map (fun k => 950 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_20 :
    ((List.range 50).map (fun k => 1000 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_21 :
    ((List.range 50).map (fun k => 1050 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_22 :
    ((List.range 50).map (fun k => 1100 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_23 :
    ((List.range 50).map (fun k => 1150 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_24 :
    ((List.range 50).map (fun k => 1200 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_25 :
    ((List.range 50).map (fun k => 1250 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_26 :
    ((List.range 50).map (fun k => 1300 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_27 :
    ((List.range 50).map (fun k => 1350 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_28 :
    ((List.range 50).map (fun k => 1400 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_29 :
    ((List.range 50).map (fun k => 1450 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_30 :
    ((List.range 50).map (fun k => 1500 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_31 :
    ((List.range 50).map (fun k => 1550 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_32 :
    ((List.range 50).map (fun k => 1600 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_33 :
    ((List.range 50).map (fun k => 1650 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_34 :
    ((List.range 50).map (fun k => 1700 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_chunk_35 :
    ((List.range 21).map (fun k => 1750 + k)).all (fun t => decide (srcS t < 27794)) = true := by
  decide

private theorem srcS_of_chunk (t : ℕ) (ht : t < 1771) : srcS t < 27794 := by
  if h : t < 50 then
    have hk : t - 0 < 50 := by omega
    have hall := srcS_chunk_0
    have hmem : 0 + (t - 0) ∈ (List.range 50).map (fun k => 0 + k) := by
      refine List.mem_map.mpr ⟨t - 0, List.mem_range.mpr hk, by omega⟩
    have : (0 + (t - 0)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 100 then
    have hk : t - 50 < 50 := by omega
    have hall := srcS_chunk_1
    have hmem : 50 + (t - 50) ∈ (List.range 50).map (fun k => 50 + k) := by
      refine List.mem_map.mpr ⟨t - 50, List.mem_range.mpr hk, by omega⟩
    have : (50 + (t - 50)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 150 then
    have hk : t - 100 < 50 := by omega
    have hall := srcS_chunk_2
    have hmem : 100 + (t - 100) ∈ (List.range 50).map (fun k => 100 + k) := by
      refine List.mem_map.mpr ⟨t - 100, List.mem_range.mpr hk, by omega⟩
    have : (100 + (t - 100)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 200 then
    have hk : t - 150 < 50 := by omega
    have hall := srcS_chunk_3
    have hmem : 150 + (t - 150) ∈ (List.range 50).map (fun k => 150 + k) := by
      refine List.mem_map.mpr ⟨t - 150, List.mem_range.mpr hk, by omega⟩
    have : (150 + (t - 150)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 250 then
    have hk : t - 200 < 50 := by omega
    have hall := srcS_chunk_4
    have hmem : 200 + (t - 200) ∈ (List.range 50).map (fun k => 200 + k) := by
      refine List.mem_map.mpr ⟨t - 200, List.mem_range.mpr hk, by omega⟩
    have : (200 + (t - 200)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 300 then
    have hk : t - 250 < 50 := by omega
    have hall := srcS_chunk_5
    have hmem : 250 + (t - 250) ∈ (List.range 50).map (fun k => 250 + k) := by
      refine List.mem_map.mpr ⟨t - 250, List.mem_range.mpr hk, by omega⟩
    have : (250 + (t - 250)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 350 then
    have hk : t - 300 < 50 := by omega
    have hall := srcS_chunk_6
    have hmem : 300 + (t - 300) ∈ (List.range 50).map (fun k => 300 + k) := by
      refine List.mem_map.mpr ⟨t - 300, List.mem_range.mpr hk, by omega⟩
    have : (300 + (t - 300)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 400 then
    have hk : t - 350 < 50 := by omega
    have hall := srcS_chunk_7
    have hmem : 350 + (t - 350) ∈ (List.range 50).map (fun k => 350 + k) := by
      refine List.mem_map.mpr ⟨t - 350, List.mem_range.mpr hk, by omega⟩
    have : (350 + (t - 350)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 450 then
    have hk : t - 400 < 50 := by omega
    have hall := srcS_chunk_8
    have hmem : 400 + (t - 400) ∈ (List.range 50).map (fun k => 400 + k) := by
      refine List.mem_map.mpr ⟨t - 400, List.mem_range.mpr hk, by omega⟩
    have : (400 + (t - 400)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 500 then
    have hk : t - 450 < 50 := by omega
    have hall := srcS_chunk_9
    have hmem : 450 + (t - 450) ∈ (List.range 50).map (fun k => 450 + k) := by
      refine List.mem_map.mpr ⟨t - 450, List.mem_range.mpr hk, by omega⟩
    have : (450 + (t - 450)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 550 then
    have hk : t - 500 < 50 := by omega
    have hall := srcS_chunk_10
    have hmem : 500 + (t - 500) ∈ (List.range 50).map (fun k => 500 + k) := by
      refine List.mem_map.mpr ⟨t - 500, List.mem_range.mpr hk, by omega⟩
    have : (500 + (t - 500)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 600 then
    have hk : t - 550 < 50 := by omega
    have hall := srcS_chunk_11
    have hmem : 550 + (t - 550) ∈ (List.range 50).map (fun k => 550 + k) := by
      refine List.mem_map.mpr ⟨t - 550, List.mem_range.mpr hk, by omega⟩
    have : (550 + (t - 550)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 650 then
    have hk : t - 600 < 50 := by omega
    have hall := srcS_chunk_12
    have hmem : 600 + (t - 600) ∈ (List.range 50).map (fun k => 600 + k) := by
      refine List.mem_map.mpr ⟨t - 600, List.mem_range.mpr hk, by omega⟩
    have : (600 + (t - 600)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 700 then
    have hk : t - 650 < 50 := by omega
    have hall := srcS_chunk_13
    have hmem : 650 + (t - 650) ∈ (List.range 50).map (fun k => 650 + k) := by
      refine List.mem_map.mpr ⟨t - 650, List.mem_range.mpr hk, by omega⟩
    have : (650 + (t - 650)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 750 then
    have hk : t - 700 < 50 := by omega
    have hall := srcS_chunk_14
    have hmem : 700 + (t - 700) ∈ (List.range 50).map (fun k => 700 + k) := by
      refine List.mem_map.mpr ⟨t - 700, List.mem_range.mpr hk, by omega⟩
    have : (700 + (t - 700)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 800 then
    have hk : t - 750 < 50 := by omega
    have hall := srcS_chunk_15
    have hmem : 750 + (t - 750) ∈ (List.range 50).map (fun k => 750 + k) := by
      refine List.mem_map.mpr ⟨t - 750, List.mem_range.mpr hk, by omega⟩
    have : (750 + (t - 750)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 850 then
    have hk : t - 800 < 50 := by omega
    have hall := srcS_chunk_16
    have hmem : 800 + (t - 800) ∈ (List.range 50).map (fun k => 800 + k) := by
      refine List.mem_map.mpr ⟨t - 800, List.mem_range.mpr hk, by omega⟩
    have : (800 + (t - 800)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 900 then
    have hk : t - 850 < 50 := by omega
    have hall := srcS_chunk_17
    have hmem : 850 + (t - 850) ∈ (List.range 50).map (fun k => 850 + k) := by
      refine List.mem_map.mpr ⟨t - 850, List.mem_range.mpr hk, by omega⟩
    have : (850 + (t - 850)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 950 then
    have hk : t - 900 < 50 := by omega
    have hall := srcS_chunk_18
    have hmem : 900 + (t - 900) ∈ (List.range 50).map (fun k => 900 + k) := by
      refine List.mem_map.mpr ⟨t - 900, List.mem_range.mpr hk, by omega⟩
    have : (900 + (t - 900)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 1000 then
    have hk : t - 950 < 50 := by omega
    have hall := srcS_chunk_19
    have hmem : 950 + (t - 950) ∈ (List.range 50).map (fun k => 950 + k) := by
      refine List.mem_map.mpr ⟨t - 950, List.mem_range.mpr hk, by omega⟩
    have : (950 + (t - 950)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 1050 then
    have hk : t - 1000 < 50 := by omega
    have hall := srcS_chunk_20
    have hmem : 1000 + (t - 1000) ∈ (List.range 50).map (fun k => 1000 + k) := by
      refine List.mem_map.mpr ⟨t - 1000, List.mem_range.mpr hk, by omega⟩
    have : (1000 + (t - 1000)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 1100 then
    have hk : t - 1050 < 50 := by omega
    have hall := srcS_chunk_21
    have hmem : 1050 + (t - 1050) ∈ (List.range 50).map (fun k => 1050 + k) := by
      refine List.mem_map.mpr ⟨t - 1050, List.mem_range.mpr hk, by omega⟩
    have : (1050 + (t - 1050)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 1150 then
    have hk : t - 1100 < 50 := by omega
    have hall := srcS_chunk_22
    have hmem : 1100 + (t - 1100) ∈ (List.range 50).map (fun k => 1100 + k) := by
      refine List.mem_map.mpr ⟨t - 1100, List.mem_range.mpr hk, by omega⟩
    have : (1100 + (t - 1100)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 1200 then
    have hk : t - 1150 < 50 := by omega
    have hall := srcS_chunk_23
    have hmem : 1150 + (t - 1150) ∈ (List.range 50).map (fun k => 1150 + k) := by
      refine List.mem_map.mpr ⟨t - 1150, List.mem_range.mpr hk, by omega⟩
    have : (1150 + (t - 1150)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 1250 then
    have hk : t - 1200 < 50 := by omega
    have hall := srcS_chunk_24
    have hmem : 1200 + (t - 1200) ∈ (List.range 50).map (fun k => 1200 + k) := by
      refine List.mem_map.mpr ⟨t - 1200, List.mem_range.mpr hk, by omega⟩
    have : (1200 + (t - 1200)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 1300 then
    have hk : t - 1250 < 50 := by omega
    have hall := srcS_chunk_25
    have hmem : 1250 + (t - 1250) ∈ (List.range 50).map (fun k => 1250 + k) := by
      refine List.mem_map.mpr ⟨t - 1250, List.mem_range.mpr hk, by omega⟩
    have : (1250 + (t - 1250)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 1350 then
    have hk : t - 1300 < 50 := by omega
    have hall := srcS_chunk_26
    have hmem : 1300 + (t - 1300) ∈ (List.range 50).map (fun k => 1300 + k) := by
      refine List.mem_map.mpr ⟨t - 1300, List.mem_range.mpr hk, by omega⟩
    have : (1300 + (t - 1300)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 1400 then
    have hk : t - 1350 < 50 := by omega
    have hall := srcS_chunk_27
    have hmem : 1350 + (t - 1350) ∈ (List.range 50).map (fun k => 1350 + k) := by
      refine List.mem_map.mpr ⟨t - 1350, List.mem_range.mpr hk, by omega⟩
    have : (1350 + (t - 1350)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 1450 then
    have hk : t - 1400 < 50 := by omega
    have hall := srcS_chunk_28
    have hmem : 1400 + (t - 1400) ∈ (List.range 50).map (fun k => 1400 + k) := by
      refine List.mem_map.mpr ⟨t - 1400, List.mem_range.mpr hk, by omega⟩
    have : (1400 + (t - 1400)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 1500 then
    have hk : t - 1450 < 50 := by omega
    have hall := srcS_chunk_29
    have hmem : 1450 + (t - 1450) ∈ (List.range 50).map (fun k => 1450 + k) := by
      refine List.mem_map.mpr ⟨t - 1450, List.mem_range.mpr hk, by omega⟩
    have : (1450 + (t - 1450)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 1550 then
    have hk : t - 1500 < 50 := by omega
    have hall := srcS_chunk_30
    have hmem : 1500 + (t - 1500) ∈ (List.range 50).map (fun k => 1500 + k) := by
      refine List.mem_map.mpr ⟨t - 1500, List.mem_range.mpr hk, by omega⟩
    have : (1500 + (t - 1500)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 1600 then
    have hk : t - 1550 < 50 := by omega
    have hall := srcS_chunk_31
    have hmem : 1550 + (t - 1550) ∈ (List.range 50).map (fun k => 1550 + k) := by
      refine List.mem_map.mpr ⟨t - 1550, List.mem_range.mpr hk, by omega⟩
    have : (1550 + (t - 1550)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 1650 then
    have hk : t - 1600 < 50 := by omega
    have hall := srcS_chunk_32
    have hmem : 1600 + (t - 1600) ∈ (List.range 50).map (fun k => 1600 + k) := by
      refine List.mem_map.mpr ⟨t - 1600, List.mem_range.mpr hk, by omega⟩
    have : (1600 + (t - 1600)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 1700 then
    have hk : t - 1650 < 50 := by omega
    have hall := srcS_chunk_33
    have hmem : 1650 + (t - 1650) ∈ (List.range 50).map (fun k => 1650 + k) := by
      refine List.mem_map.mpr ⟨t - 1650, List.mem_range.mpr hk, by omega⟩
    have : (1650 + (t - 1650)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else if h : t < 1750 then
    have hk : t - 1700 < 50 := by omega
    have hall := srcS_chunk_34
    have hmem : 1700 + (t - 1700) ∈ (List.range 50).map (fun k => 1700 + k) := by
      refine List.mem_map.mpr ⟨t - 1700, List.mem_range.mpr hk, by omega⟩
    have : (1700 + (t - 1700)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this
  else
    have ht0 : 1750 ≤ t := by omega
    have hk : t - 1750 < 21 := by omega
    have hall := srcS_chunk_35
    have hmem : 1750 + (t - 1750) ∈ (List.range 21).map (fun k => 1750 + k) := by
      refine List.mem_map.mpr ⟨t - 1750, List.mem_range.mpr hk, ?_⟩
      omega
    have : (1750 + (t - 1750)) = t := by omega
    rw [this] at hmem
    have := (List.all_eq_true.1 hall) _ hmem
    exact of_decide_eq_true this

theorem solution (t : ℕ) (ht : t < v) : srcS t < NR := by
  have ht' : t < 1771 := by simpa [v] using ht
  simpa [NR] using srcS_of_chunk t ht'

