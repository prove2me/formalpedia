-- Prove2me | solution 1 for Furedi.ncard_comap_le_turanNumber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:23:20.175082+00:00
-- url     : https://prove2.me/submissions/9aa2d1ff-6245-4ee4-8aae-591b713cfa0f

module
public import Mathlib
public import Definitions.hex_e1.hex_32.Def_StabilityLib_Furedi

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open Furedi
variable {V : Type*} [Fintype V]
namespace Furedi
theorem _root_.solution {p : ℕ} (f : V → Fin p) :
    ((⊤ : SimpleGraph (Fin p)).comap f).edgeSet.ncard ≤ (SimpleGraph.turanGraph (card V) p).edgeFinset.card := by
  classical
  have hc : ((⊤ : SimpleGraph (Fin p)).comap f).Colorable p := by
    simpa using (Coloring.mk f (fun h => by simpa using h) :
      ((⊤ : SimpleGraph (Fin p)).comap f).Coloring (Fin p)).colorable
  have := (hc.cliqueFree (Nat.lt_succ_self p)).card_edgeFinset_le
  dsimp only at this
  rw [← SimpleGraph.card_edgeFinset_turanGraph] at this
  rwa [← Set.ncard_coe_finset, coe_edgeFinset] at this
end Furedi
