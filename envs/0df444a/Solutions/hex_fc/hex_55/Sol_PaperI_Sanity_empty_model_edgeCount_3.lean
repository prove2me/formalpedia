-- Prove2me | solution 3 for PaperI.Sanity.empty_model_edgeCount
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:17:31.2338+00:00
-- url     : https://prove2.me/submissions/b768ec97-b03e-4020-b11b-e4065f13e0de

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
theorem solution : (Split.ofEquiv (⊥ : SimpleGraph (Fin 2)) eEmpty).edgeCount = 0 := by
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
  | (try unfold SimpleGraph; try unfold eEmpty; try unfold edgeCount; first | rfl | simp_all | ring | omega | grind | aesop)
