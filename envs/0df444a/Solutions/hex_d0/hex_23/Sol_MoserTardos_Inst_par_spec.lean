-- Prove2me | solution 1 for MoserTardos.Inst.par_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:39:06.12464+00:00
-- url     : https://prove2.me/submissions/df1007a0-818d-44fc-810b-70b7f31dd933

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree

set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
variable (T : ι → ℕ → α) (s : ℕ)
variable {T s}
variable {j₀ : Fin n}
namespace MoserTardos.Inst
theorem _root_.solution {r u : ℕ} (h : I.par T s r = some u) :
    r < u ∧ u ≤ s ∧ I.Adj (I.logAt T r) (I.logAt T u) ∧ I.Mem T s u ∧ I.Mem T s r ∧
      I.dp T s r = I.dp T s u + 1 := by
  classical
  unfold par at h
  split_ifs at h with h'
  · obtain rfl := Option.some.inj h
    exact Nat.find_spec h'
end MoserTardos.Inst
