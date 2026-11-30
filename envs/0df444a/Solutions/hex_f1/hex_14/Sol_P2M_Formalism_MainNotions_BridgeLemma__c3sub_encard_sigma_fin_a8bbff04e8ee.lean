-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__c3sub_encard_sigma_fin_a8bbff04e8ee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:04:24.161048+00:00
-- url     : https://prove2.me/submissions/68575dde-9fd8-4685-a44f-4d39fae480c6

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
import Definitions.hex_3a.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenusMassPosOfMassLowerBound
import Theorems.hex_68.hex_46.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3sub_encard_cover_ca715a538c91

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {α β : Type*} (B : α → Set β) (b : ℝ≥0∞) (s : Finset α)
    (h : ∀ a ∈ s, (((B a).encard : ℕ∞) : ℝ≥0∞) ≤ b) :
    ((({p : α × β | p.1 ∈ s ∧ p.2 ∈ B p.1}).encard : ℕ∞) : ℝ≥0∞) ≤ (s.card : ℝ≥0∞) * b := by
  have hsub : {p : α × β | p.1 ∈ s ∧ p.2 ∈ B p.1} ⊆ ⋃ a ∈ s, (Prod.mk a '' B a) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact Set.mem_iUnion₂.mpr ⟨x, hx, y, hy, rfl⟩
  calc ((({p : α × β | p.1 ∈ s ∧ p.2 ∈ B p.1}).encard : ℕ∞) : ℝ≥0∞)
      ≤ ∑ a ∈ s, (((Prod.mk a '' B a).encard : ℕ∞) : ℝ≥0∞) := c3sub_encard_cover s _ _ hsub
    _ ≤ ∑ _a ∈ s, b := by
        apply Finset.sum_le_sum
        intro a ha
        calc (((Prod.mk a '' B a).encard : ℕ∞) : ℝ≥0∞) ≤ (((B a).encard : ℕ∞) : ℝ≥0∞) :=
              ENat.toENNReal_le.mpr (Set.encard_image_le _ _)
          _ ≤ b := h a ha
    _ = (s.card : ℝ≥0∞) * b := by rw [Finset.sum_const, nsmul_eq_mul]
end Formalism.MainNotions.BridgeLemma₂
