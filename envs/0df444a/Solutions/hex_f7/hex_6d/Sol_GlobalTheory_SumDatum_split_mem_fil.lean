-- Prove2me | solution 1 for GlobalTheory.SumDatum.split_mem_fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:58:31.5501+00:00
-- url     : https://prove2.me/submissions/499402ed-f87e-428d-9c76-ae87b0043e44

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_d2.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAinfSandwichDatumBlockSumStatement
import Definitions.hex_0c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrallyClosedOfIntegers
import Theorems.hex_4b.hex_6c.Thm_GlobalTheory_SumDatum_append_mem_fil_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.SumDatum
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] {ε : PreTilt O p} {h₁ h₂ : ℕ}
  {D : Datum ε (h₁ + h₂) ℤ_[p]} {D₁ : Datum ε h₁ ℤ_[p]} {D₂ : Datum ε h₂ ℤ_[p]}
namespace GlobalTheory.SumDatum
theorem _root_.solution (hb : ∀ x y, D.bb (Fin.append x y) = Fin.append (D₁.bb x) (D₂.bb y))
    (z : Fin (h₁ + h₂) → O) (hz : z ∈ D.Fil) :
    (fun i => z (Fin.castAdd h₂ i)) ∈ D₁.Fil ∧ (fun j => z (Fin.natAdd h₁ j)) ∈ D₂.Fil :=
  (append_mem_fil_iff hb _ _).1 (by rwa [Fin.append_castAdd_natAdd])
end GlobalTheory.SumDatum
