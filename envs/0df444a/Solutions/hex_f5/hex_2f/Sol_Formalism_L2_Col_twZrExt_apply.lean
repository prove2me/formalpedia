-- Prove2me | solution 1 for Formalism.L2.Col.twZrExt_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T01:17:43.690542+00:00
-- url     : https://prove2.me/submissions/92ad2834-5183-4a10-89dc-c65ef38092f4

import Definitions.hex_9e.hex_51.Def_Formalism_LocalToGlobal_Columns_ChainTwMain
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalToGlobal_Columns_ChainTwZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {k : Type} [Field k] {n c : ℕ}
theorem solution (g : (Fin n → k) ≃ₗ[k] (Fin n → k)) (v : Fin (n + c) → k) :
    twZrExt (c := c) g v = twZrMap g.toLinearMap v := by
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
  | (try unfold twZrMap; try unfold g.toLinearMap; first | rfl | simp_all | ring | omega | grind | aesop)
