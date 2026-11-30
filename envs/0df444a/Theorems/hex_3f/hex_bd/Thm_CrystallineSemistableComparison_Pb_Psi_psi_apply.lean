-- Prove2me | Theorems.hex_3f.hex_bd.Thm_CrystallineSemistableComparison_Pb_Psi_psi_apply
-- name    : CrystallineSemistableComparison.Pb.Psi.psi_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:28:46.486851+00:00
-- url     : https://prove2.me/theorems/3fbda91e-bbf2-41d3-83d5-ece410de5420
-- title:
--   Psi: psi apply
-- statement:
--   The Psi construction uses the psi apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusWittActions/PsiApply.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusWittActions/PsiApply.lean#L52-L54

import Mathlib
import Definitions.hex_8b.hex_43.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_PsiApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Psi
variable {W A C₀ : Type} [CommRing W] [CommRing A] [CommRing C₀] [Algebra W A]
  {K₀ : Type} [Field K₀] [Algebra W K₀] {L : Type*} [AddCommGroup L] [Module W L]

theorem CrystallineSemistableComparison.Pb.Psi.psi_apply (c : A →+* C₀) (k : K₀ →+* C₀) (hk : ∀ w : W, k (algebraMap W K₀ w) = c (algebraMap W A w)) (u : C₀)
    {Λ : Type*} [AddCommGroup Λ] (α : Λ →+ A ⊗[W] L) (x : Λ) (f : Module.Dual K₀ (K₀ ⊗[W] L)) :
    psi c k hk u α x f = u * T c k hk f (α x) := by sorry
