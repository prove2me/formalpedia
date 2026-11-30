-- Prove2me | solution 1 for PiecesCounted.assumeAlg_runs_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:04:10.524061+00:00
-- url     : https://prove2.me/submissions/3de0e03a-d1ec-4ccf-b51a-03f04af0d4ef

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_00.hex_98.Def_PiecesCountedStatement
import Definitions.hex_3d.hex_35.Def_PiecesCounted_Sizes
import Definitions.hex_44.hex_21.Def_ToTuring_Poly_Comb
import Definitions.hex_d9.hex_e7.Def_GeneralPieces_Trim_Prog
import Mathlib.Tactic
import Definitions.hex_f3.hex_53.Def_PiecesCounted_Trimmed
import Theorems.hex_48.hex_36.Thm_Groundwork_Stepped_bind_runs
import Theorems.hex_a6.hex_d1.Thm_Groundwork_Stepped_branch_runs_inl
import Theorems.hex_f6.hex_58.Thm_Groundwork_Stepped_mapIn_runs
import Theorems.hex_bf.hex_c2.Thm_Groundwork_Stepped_ofFun_runs


set_option autoImplicit false
section
section
open PiecesCounted
open Finset Groundwork Groundwork.Prog ClauseBound.Alg
namespace PiecesCounted
theorem _root_.solution {Alg : Stepped (List Unit × Question) Answer} {g : List Unit × Question} {a₀ a : Answer} {t S : ℕ} (h1 : Alg.Runs (firstQ g) t S a₀) (h2 : afterFirst (g, a₀) = .inl a) :
    (assumeAlg Alg).Runs g (t + 1 + 1) (max (size g + S) (max (size a) (size a) + 1 + 1) + 1) a :=
  Stepped.bind_runs (Stepped.mapIn_runs h1) (Stepped.branch_runs_inl h2 (Stepped.ofFun_runs (fun a : Answer => a) a))
end PiecesCounted
