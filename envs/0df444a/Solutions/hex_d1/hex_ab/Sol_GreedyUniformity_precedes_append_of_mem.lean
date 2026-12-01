-- Prove2me | solution 1 for GreedyUniformity.precedes_append_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:50:13.953983+00:00
-- url     : https://prove2.me/submissions/27d9376f-9b05-41ef-837f-2c98303b8be6

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution {a b : List V} {u v : V}
    (hu : u ∈ a) (hv : v ∈ b) :
    Precedes (a ++ b) u v := by
  rcases List.append_of_mem hu with ⟨a₁, a₂, rfl⟩
  rcases List.append_of_mem hv with ⟨b₁, b₂, rfl⟩
  refine ⟨a₁, a₂ ++ b₁, b₂, ?_⟩
  simp [List.append_assoc]
end GreedyUniformity
