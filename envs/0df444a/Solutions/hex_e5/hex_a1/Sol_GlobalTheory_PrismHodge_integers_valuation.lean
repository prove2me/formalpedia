-- Prove2me | solution 1 for GlobalTheory.PrismHodge.integers_valuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:26:08.290778+00:00
-- url     : https://prove2.me/submissions/de52bedd-168a-48a4-bc9e-3e251c299693

import Mathlib
import Definitions.hex_b0.hex_98.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonneAt_6d5b8d090c035a09
import Definitions.hex_a9.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeAtOfPrismaticDieudonneAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector Ideal TensorProduct Coalgebra
open GlobalTheory GlobalTheory.PrismHodge
open GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
variable {p : ℕ} [Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra ℚ_[p] C]
  {O : Type} [CommRing O] [Algebra O C] (H : IsIntegers O C)
include H
namespace GlobalTheory.PrismHodge
theorem _root_.solution [IsUltrametricDist C] :
    (NormedField.valuation (K := C)).Integers O where
  hom_inj := H.inj
  map_le_one a := by
    rw [NormedField.valuation_apply]
    exact_mod_cast (H.mem_iff _).1 ⟨a, rfl⟩
  exists_of_le_one x hx := (H.mem_iff x).2 (by
    rw [NormedField.valuation_apply] at hx
    exact_mod_cast hx)
end GlobalTheory.PrismHodge
