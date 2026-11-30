-- Prove2me | solution 1 for GlobalTheory.T.tilt_lattice_bound_second
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:53:23.778747+00:00
-- url     : https://prove2.me/submissions/3ab32297-86a3-42ed-a215-f09c46ffe9e1

import Mathlib
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecond
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_a5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecondStatement
import Theorems.hex_e2.hex_2d.Thm_GlobalTheory_IotaDet_iota_existsUnique_bijective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O →
    ∀ (ε : PreTilt O p), IsPrimitiveRoot (GlobalTheory.Sandwich.root ε).untilt p →
    ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ]
      [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ] (N h : ℕ), h = Module.finrank ℤ_[p] Λ * N →
      ∀ (D : GlobalTheory.Sandwich.Datum ε h Λ) (τ : Λ →+* O),
        (∃! ι, GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.IsIota C D τ N ι) ∧
          ∀ ι, GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.IsIota C D τ N ι → Function.Bijective ι := by
  first | exact @GlobalTheory.IotaDet.iota_existsUnique_bijective | exact GlobalTheory.IotaDet.iota_existsUnique_bijective | (intros; apply GlobalTheory.IotaDet.iota_existsUnique_bijective <;> assumption)
end _root_.GlobalTheory.T
