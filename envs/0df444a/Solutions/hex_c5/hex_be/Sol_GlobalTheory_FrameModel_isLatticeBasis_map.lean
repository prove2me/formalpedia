-- Prove2me | solution 1 for GlobalTheory.FrameModel.isLatticeBasis_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:32:06.822127+00:00
-- url     : https://prove2.me/submissions/00004c95-eb83-429d-b99b-07bde63921db

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_a2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanValuationSubringIff
import Definitions.hex_0d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumEigenMultiplicityStatement
import Definitions.hex_33.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisQuotientLatticeEigenStatement
import Definitions.hex_d2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantPropertyStatement
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerMapsEigenspacesStatement
import Definitions.hex_ad.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRankEqFinrankEigenInterStatement
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarActionStatement
import Definitions.hex_b9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomEqCanonicalStatement
import Definitions.hex_4e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomsDvrCardEqFinrankStatement
import Definitions.hex_d4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDetRelationHerbrandEigenspaceStatement
import Definitions.hex_5c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiEigenSublatticeFreeEqDifferentScaledStatement
import Definitions.hex_48.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDetRelationOfLsmulShiftStatement
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanOfIsLatticeBasis
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemFiltrationOfComponentsMemEigenSpanStatement
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantOrder
import Theorems.hex_16.hex_92.Thm_GlobalTheory_FrameModel_mem_span_valuationSubring_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv GlobalTheory.FrameModel Matrix TensorProduct
open GlobalTheory GlobalTheory.FrameModel
variable {C : Type} [Field C] (v : Valuation C NNReal) {O : Type} [CommRing O] [Algebra O C]
namespace GlobalTheory.FrameModel
theorem _root_.solution (hv : v.Integers O) {h N n : ℕ} (π : (Fin h → C) →ₗ[C] (Fin N → C))
    (E : Submodule C (Fin h → C)) (hE : ∀ x ∈ E, π x = 0 → x = 0) (y : Fin n → Fin h → C)
    (hy : ∀ i, y i ∈ E) (hli : LinearIndependent C y)
    (L : Submodule v.valuationSubring (Fin N → C))
    (hL : ∀ w, w ∈ L ↔ ∃ x ∈ Submodule.span O (Set.range y), π x = w) :
    GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.IsLatticeBasis v (fun i => π (y i)) L := by
  constructor
  · refine hli.map (f := π) ?_
    rw [Submodule.disjoint_def]
    intro x hx hx0
    refine hE x ?_ hx0
    exact (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hy i)) hx
  · ext w
    rw [mem_span_valuationSubring_iff v hv, hL]
    have : Set.range (fun i => π (y i)) = (π.restrictScalars O) '' Set.range y := by
      rw [← Set.range_comp]; rfl
    rw [this, ← Submodule.map_span, Submodule.mem_map]
    rfl
end GlobalTheory.FrameModel
