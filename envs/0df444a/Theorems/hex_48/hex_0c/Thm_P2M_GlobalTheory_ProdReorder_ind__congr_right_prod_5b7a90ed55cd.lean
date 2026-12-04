-- Prove2me | Theorems.hex_48.hex_0c.Thm_P2M_GlobalTheory_ProdReorder_ind__congr_right_prod_5b7a90ed55cd
-- name    : P2M_GlobalTheory_ProdReorder_ind__congr_right_prod_5b7a90ed55cd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:44:24.737689+00:00
-- url     : https://prove2.me/theorems/480c754d-955d-540b-afff-4a1a88f41c37
-- title:
--   P2 M Global Theory Prod Reorder ind  congr right prod 5b7a90ed55cd: P2 M Global Theory Prod Reorder ind  congr right prod 5b7a90ed55cd
-- statement:
--   The P2 M Global Theory Prod Reorder ind  congr right prod 5b7a90ed55cd construction uses the P2 M Global Theory Prod Reorder ind  congr right prod 5b7a90ed55cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MultiProdHeadComp.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MultiProdHeadComp.lean#L16-L22

import Mathlib
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MultiProdCompCongr
import Definitions.hex_78.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MultiProdHeadComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead
open scoped TensorProduct
open GlobalTheory GlobalTheory.ProdReorder
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V₀ V₁ V₂ V₃ V₄ V₅ : Type} [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup V₃] [Module ℂ V₃] [AddCommGroup V₄] [Module ℂ V₄]
  [AddCommGroup V₅] [Module ℂ V₅]

theorem P2M_GlobalTheory_ProdReorder_ind__congr_right_prod_5b7a90ed55cd {a b c N M : ℕ} (h : a + M = N) (h' : b + c = M)
    (ρ₀ : Representation ℂ (GL (Fin a) k) V₀) (ρ₁ : Representation ℂ (GL (Fin b) k) V₁)
    (ρ₂ : Representation ℂ (GL (Fin c) k) V₂) (μ : Representation ℂ (GL (Fin M) k) V₃)
    (φ : Nonempty (μ.Equiv (ind₂ (stdSum h') (extTensor ρ₁ ρ₂)))) :
    Nonempty ((ind₂ (stdSum h) (extTensor ρ₀ μ)).Equiv
      (ind₂ (stdSum h) (extTensor ρ₀ (ind₂ (stdSum h') (extTensor ρ₁ ρ₂))))) := by sorry

alias «GlobalTheory».«ProdReorder».«ind₂_congr_right_prod» := P2M_GlobalTheory_ProdReorder_ind__congr_right_prod_5b7a90ed55cd
