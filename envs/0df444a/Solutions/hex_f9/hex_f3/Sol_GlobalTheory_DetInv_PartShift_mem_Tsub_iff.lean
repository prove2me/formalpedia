-- Prove2me | solution 1 for GlobalTheory.DetInv.PartShift.mem_Tsub_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:41:59.193898+00:00
-- url     : https://prove2.me/submissions/fc79540a-c73d-4c68-ad4b-dc7f44867d79

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_e5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarAction
import Definitions.hex_ba.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqOfInverse

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv GlobalTheory.DetInv.PartShift
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] (C : Type) [Field C] [Algebra O C]
  {ε : PreTilt O p} {h : ℕ} {Λ : Type} [CommRing Λ] [Algebra ℤ_[p] Λ]
namespace GlobalTheory.DetInv.PartShift
theorem _root_.solution (D : Datum ε h Λ) (σ : Λ →+* O) (t : Fin h → O) :
    t ∈ D.Tsub σ ↔ ∀ a, (actT D a).map (algebraMap O O) *ᵥ t = algebraMap O O (σ a) • t := by
  simp [Datum.Tsub, actT, Submodule.mem_iInf, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
end GlobalTheory.DetInv.PartShift
