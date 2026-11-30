-- Prove2me | solution 1 for FreeCode.stTied
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:51:24.396385+00:00
-- url     : https://prove2.me/submissions/033d46cf-11e6-4703-83ea-09b7906e7955

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_3f.hex_81.Def_FreeCode_Defs
import Definitions.hex_26.hex_0e.Def_FreeCode_Reader
import Definitions.hex_74.hex_a1.Def_FreeCode_ReaderCert
import Definitions.hex_d8.hex_93.Def_FreeCode_Behind
import Definitions.hex_8c.hex_0c.Def_SplitSat_Walk
import Definitions.hex_ac.hex_83.Def_SplitSat_Cert
import Definitions.hex_b7.hex_b6.Def_SplitSat_Procedure
import Definitions.hex_6a.hex_36.Def_SplitSat_Simulate
import Definitions.hex_ab.hex_97.Def_SplitSat_Main
import Definitions.hex_a7.hex_41.Def_SparsifyWidthK_Poly_Sparsify
import Definitions.hex_e0.hex_c6.Def_ToTuring_Poly_Basic
import Mathlib.Tactic
import Definitions.hex_e2.hex_30.Def_FreeCode_Tied
import Theorems.hex_8d.hex_cf.Thm_FreeCode_tied_of_decidesW
import Theorems.hex_f9.hex_5c.Thm_FreeCode_readFree_polyT
import Theorems.hex_6d.hex_77.Thm_FreeCode_reads_readFree
import Theorems.hex_d1.hex_80.Thm_SplitSat_reduceCore_polyTimeSteps
import Theorems.hex_21.hex_f7.Thm_SplitSat_stCore3
import Theorems.hex_bf.hex_ed.Thm_SplitSat_stReduceCore
import Theorems.hex_93.hex_14.Thm_SplitSat_stSparsifyK
import Theorems.hex_d9.hex_ff.Thm_WidthK_Prog_certStep


set_option autoImplicit false
section
section
open FreeCode
open Groundwork Groundwork.Prog WidthK.Prog UniformInK Paper SplitSat
namespace FreeCode
theorem _root_.solution : StTied := fun k hk δ hδ => by
  have hδ2 : 0 < δ / 2 := by positivity
  obtain ⟨τ, Dd, B, Sk, hsp⟩ := stSparsifyK k hk (δ / 2 / 3) (by positivity)
  have hk3 : (0 : ℝ) ≤ (k : ℝ) - 3 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hpos : (0 : ℝ) < 1 + ((k : ℝ) - 3) * B := by
    have := mul_nonneg hk3 (Nat.cast_nonneg (α := ℝ) B)
    linarith
  have h0 : 0 < δ / 2 / 3 / (1 + ((k : ℝ) - 3) * B) := div_pos (by positivity) hpos
  obtain ⟨ℓ₃, τ₃, hp, c₃, hD⟩ := stCore3 _ h0
  obtain ⟨c₀, hR⟩ := stReduceCore k hk (δ / 2) hδ2 τ Dd B Sk hsp (core3 ℓ₃ τ₃) _ c₃ h0.le (le_of_eq (div_mul_cancel₀ _ hpos.ne')) hD
  obtain ⟨M, c, q, h⟩ := tied_of_decidesW hδ (reduceCore_polyTimeSteps (certStep (thetaU τ) k) hp) hR
  exact ⟨readFree, τ, ℓ₃, τ₃, M, c, q, readFree_polyT, reads_readFree, h⟩
end FreeCode
