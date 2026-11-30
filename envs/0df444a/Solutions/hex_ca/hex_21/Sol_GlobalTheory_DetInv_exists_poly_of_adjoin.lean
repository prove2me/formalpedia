-- Prove2me | solution 1 for GlobalTheory.DetInv.exists_poly_of_adjoin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:23:16.563592+00:00
-- url     : https://prove2.me/submissions/f78eec4d-1066-48a0-9744-e19e1ee24dea

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_a6.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantFrameComparisonStatement
import Definitions.hex_6d.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaProjectionStatement
import Definitions.hex_3d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProjectionIntertwiningStatement
import Definitions.hex_17.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTensorExists
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomsDvrCardEqFinrank
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_24.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantProperty
import Theorems.hex_15.hex_28.Thm_GlobalTheory_DetInv_sigma_algebraMap_of_isTheta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] {Λ : Type} [CommRing Λ] [Algebra ℤ_[p] Λ]
namespace GlobalTheory.DetInv
theorem _root_.solution (α : Λ) (hα : Algebra.adjoin ℤ_[p] {α} = ⊤) (l : Λ) :
    ∃ g : Polynomial O, ∀ (σ : Λ →+* O) (f : RL p O Λ →+* O), IsTheta σ f → σ l = g.eval (σ α) := by
  have hl : l ∈ Algebra.adjoin ℤ_[p] {α} := hα ▸ Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hl
  obtain ⟨g, rfl⟩ := (AlgHom.mem_range _).mp hl
  refine ⟨g.map (padicToO p O), fun σ f hf => ?_⟩
  rw [Polynomial.eval_map, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1
  ext c
  exact sigma_algebraMap_of_isTheta hf c
end GlobalTheory.DetInv
