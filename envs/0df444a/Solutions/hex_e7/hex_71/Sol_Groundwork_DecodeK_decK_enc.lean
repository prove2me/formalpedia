-- Prove2me | solution 1 for Groundwork.DecodeK.decK_enc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T17:33:56.581781+00:00
-- url     : https://prove2.me/submissions/19a3595c-b636-462f-b522-8a499b1d00a6

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_72.hex_33.Def_KSatStatement
import Definitions.hex_d4.hex_ec.Def_StepMachines_Prog_Decode
import Definitions.hex_d4.hex_ec.Def_StepMachines_Prog_Decode
import Definitions.hex_d4.hex_ec.Def_StepMachines_Prog_Decode
import Definitions.hex_bb.hex_ad.Def_StepMachines_Math_Formula
import Definitions.hex_bb.hex_ad.Def_StepMachines_Math_Formula
import Definitions.hex_12.hex_fd.Def_WidthK_Decode
import Theorems.hex_e9.hex_06.Thm_Groundwork_DecodeK_length_blk
import Theorems.hex_7b.hex_62.Thm_Groundwork_DecodeK_clauseDec_blk
import Theorems.hex_0d.hex_2d.Thm_Groundwork_DecodeK_enc_eq
import Theorems.hex_52.hex_af.Thm_Groundwork_DecodeK_length_body
import Theorems.hex_2e.hex_64.Thm_Groundwork_Decode_block_flatten
import Theorems.hex_63.hex_6e.Thm_Groundwork_Decode_clauseDec_blk
import Theorems.hex_29.hex_ff.Thm_Groundwork_Decode_dropWhile_header
import Theorems.hex_74.hex_b0.Thm_Groundwork_Decode_enc_eq
import Theorems.hex_33.hex_73.Thm_Groundwork_Decode_length_blk
import Theorems.hex_e0.hex_44.Thm_Groundwork_Decode_length_body
import Theorems.hex_2a.hex_9e.Thm_Groundwork_Decode_takeWhile_header
import Theorems.hex_0b.hex_4a.Thm_Groundwork_Decode_width_eq
import Theorems.hex_cf.hex_4e.Thm_Groundwork_length_toWord
import Theorems.hex_37.hex_fd.Thm_Groundwork_mem_words
attribute [local simp] Groundwork.length_toWord
attribute [local simp] Groundwork.mem_words



set_option autoImplicit false
section
open Groundwork Groundwork.DecodeK
open Sat3 (Lit CNF Satisfiable slot)
open SatK
open Groundwork.Decode
namespace Groundwork.DecodeK
theorem _root_.solution {k n : ℕ} (hk : 1 ≤ k) {φ : CNF n} (hφ : ∀ C ∈ φ, C.length ≤ k) :
    decK k (enc k φ) = (n, toN φ) := by
  have hB : 0 < k * (Nat.log2 (2 * n) + 1) := Nat.mul_pos hk (Nat.succ_pos _)
  simp only [decK, enc_eq, takeWhile_header, dropWhile_header, List.length_replicate, List.tail_cons, width_eq,
    length_body, Nat.mul_div_cancel _ hB, List.take_range, toN]
  congr 1
  rw [min_eq_left (Nat.le_mul_of_pos_right _ hB)]
  refine List.ext_getElem (by simp) fun c h1 h2 => ?_
  have hc : c < φ.length := by simpa using h1
  simp only [List.getElem_map, List.getElem_range]
  rw [block_flatten (fun l hl => by obtain ⟨C, _, rfl⟩ := List.mem_map.1 hl; exact length_blk k n C) c (by simpa using hc),
    List.getElem_map, clauseDec_blk (hφ _ (List.getElem_mem hc))]
end Groundwork.DecodeK
