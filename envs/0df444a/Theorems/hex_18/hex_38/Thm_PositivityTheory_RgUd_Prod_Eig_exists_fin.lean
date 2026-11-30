-- Prove2me | Theorems.hex_18.hex_38.Thm_PositivityTheory_RgUd_Prod_Eig_exists_fin
-- name    : PositivityTheory.RgUd.Prod.Eig.exists_fin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:36:47.693275+00:00
-- url     : https://prove2.me/theorems/1838ed34-8c61-5b1a-8350-072e68d3b4bf
-- title:
--   Eig: exists fin
-- statement:
--   The Eig construction uses the exists fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/EigenInjectivity/SubInjective.lean#L22-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/EigenInjectivity/SubInjective.lean#L22-L54

import Mathlib
import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_4e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralCharacterEqProdSupercuspidalSupport
import Definitions.hex_fc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductTwoRepsEquivTwoBlockInduction
import Definitions.hex_9c.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_EigenInjectivity_SubInjective
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir.Leib
open scoped TensorProduct
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.Eig
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem PositivityTheory.RgUd.Prod.Eig.exists_fin (S : Module.End ℂ V) (T : Module.End ℂ W)
    (hA : ∀ a : V, ∃ U : Submodule ℂ V, FiniteDimensional ℂ U ∧ a ∈ U ∧ ∀ u ∈ U, S u ∈ U)
    (hB : ∀ b : W, ∃ U : Submodule ℂ W, FiniteDimensional ℂ U ∧ b ∈ U ∧ ∀ u ∈ U, T u ∈ U)
    (y : V ⊗[ℂ] W) : ∃ (U₁ : Submodule ℂ V) (U₂ : Submodule ℂ W), FiniteDimensional ℂ U₁ ∧
      FiniteDimensional ℂ U₂ ∧ (∀ u ∈ U₁, S u ∈ U₁) ∧ (∀ u ∈ U₂, T u ∈ U₂) ∧
      y ∈ LinearMap.range (TensorProduct.map U₁.subtype U₂.subtype) := by sorry
