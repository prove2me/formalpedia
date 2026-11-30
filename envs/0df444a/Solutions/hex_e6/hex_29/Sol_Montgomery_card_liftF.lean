-- Prove2me | solution 1 for Montgomery.card_liftF
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:19:14.803346+00:00
-- url     : https://prove2.me/submissions/80f3a9d8-335e-4524-bb02-8631e6a8e164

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
theorem _root_.solution (T : Finset {x // x ∈ U}) : #(liftF U T) = #T := card_map _
end Montgomery
