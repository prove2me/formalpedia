-- Prove2me | solution 1 for GlobalTheory.T.sandwich_datum_scalar_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:25:02.298982+00:00
-- url     : https://prove2.me/submissions/9891343a-ede3-45d8-b15a-1590811cba6d

import Mathlib
import Definitions.hex_e5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarAction
import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarActionStatement
import Theorems.hex_eb.hex_e3.Thm_GlobalTheory_DetInv_datum_scalar_intertwine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p), IsPrimitiveRoot (root ε).untilt p → ∀ (Λ : Type) [CommRing Λ] [Algebra ℤ_[p] Λ] (h : ℕ) (D : Datum ε h Λ), (∀ c : ℤ_[p], D.ρM (algebraMap ℤ_[p] Λ c) = ofPadic p O c • (1 : Matrix (Fin h) (Fin h) (Ainf p O))) ∧ D.F * D.G = mu ε • (1 : Matrix (Fin h) (Fin h) (Ainf p O)) ∧ (∀ l, D.G * D.ρM l = rhoTA D l * D.G) ∧ (∀ l, D.Ψ * (D.ρM l).map (phiInv p O) = D.ρM l * D.Ψ) ∧ ∀ l, D.Ψ' * D.ρM l = (D.ρM l).map (phiInv p O) * D.Ψ' := by
  first | exact @GlobalTheory.DetInv.datum_scalar_intertwine | exact GlobalTheory.DetInv.datum_scalar_intertwine | (intros; apply GlobalTheory.DetInv.datum_scalar_intertwine <;> assumption)
end _root_.GlobalTheory.T
