-- Prove2me | Theorems.hex_05.hex_11.Thm_P2M_GlobalTheory_ProdReorder_ind__congr_right_prod__68568934b95d
-- name    : P2M_GlobalTheory_ProdReorder_ind__congr_right_prod__68568934b95d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:52:40.181227+00:00
-- url     : https://prove2.me/theorems/051176f6-6669-52f0-aa86-3975d7532096
-- title:
--   P2 M Global Theory Prod Reorder ind  congr right prod  68568934b95d: P2 M Global Theory Prod Reorder ind  congr right prod  68568934b95d
-- statement:
--   The P2 M Global Theory Prod Reorder ind  congr right prod  68568934b95d construction uses the P2 M Global Theory Prod Reorder ind  congr right prod  68568934b95d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MultiProdHeadComp.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MultiProdHeadComp.lean#L41-L48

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

theorem P2M_GlobalTheory_ProdReorder_ind__congr_right_prod__68568934b95d {a b c d e N M : ℕ} (h : e + M = N) (h₁ : a + b = M) (h₂ : c + d = M)
    (ρ₁ : Representation ℂ (GL (Fin a) k) V₁) (ρ₂ : Representation ℂ (GL (Fin b) k) V₂)
    (ρ₃ : Representation ℂ (GL (Fin c) k) V₃) (ρ₄ : Representation ℂ (GL (Fin d) k) V₄)
    (ρ₅ : Representation ℂ (GL (Fin e) k) V₅)
    (φ : Nonempty ((ind₂ (stdSum h₁) (extTensor ρ₁ ρ₂)).Equiv (ind₂ (stdSum h₂) (extTensor ρ₃ ρ₄)))) :
    Nonempty ((ind₂ (stdSum h) (extTensor ρ₅ (ind₂ (stdSum h₁) (extTensor ρ₁ ρ₂)))).Equiv
      (ind₂ (stdSum h) (extTensor ρ₅ (ind₂ (stdSum h₂) (extTensor ρ₃ ρ₄))))) := by sorry

alias «GlobalTheory».«ProdReorder».«ind₂_congr_right_prod₂» := P2M_GlobalTheory_ProdReorder_ind__congr_right_prod__68568934b95d
