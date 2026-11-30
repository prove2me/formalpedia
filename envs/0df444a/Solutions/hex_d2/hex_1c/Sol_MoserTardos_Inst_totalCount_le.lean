-- Prove2me | solution 1 for MoserTardos.Inst.totalCount_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:54:53.186051+00:00
-- url     : https://prove2.me/submissions/56f846e6-a886-4697-83c7-d64e5c188bef

module
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main

set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
variable [Fintype ι] [Fintype α] {P : ι → α → ℝ} {x : Fin n → ℝ}
namespace MoserTardos.Inst
theorem _root_.solution (T : ι → ℕ → α) (t : ℕ) : I.totalCount T t ≤ t := by
  classical
  unfold totalCount
  exact (card_filter_le _ _).trans (card_range t).le
end MoserTardos.Inst
