-- Prove2me | solution 1 for Montgomery.mem_restrF
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:58:18.007558+00:00
-- url     : https://prove2.me/submissions/6f145e02-4e80-4614-8c27-115694b4850c

module
public import Definitions.hex_01.hex_51.Def_Montgomery_MoveAll
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
variable (U : Finset V)
variable {U}
namespace Montgomery
theorem _root_.solution {T : Finset V} {a : {x // x ∈ U}} : a ∈ restrF U T ↔ a.1 ∈ T := mem_subtype
end Montgomery
