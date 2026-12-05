-- Prove2me | Theorems.hex_36.hex_e9.Thm_GlobalTheory_SelTwistLe_mem_of_span
-- name    : GlobalTheory.SelTwistLe.mem_of_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:51:55.725703+00:00
-- url     : https://prove2.me/theorems/36e97629-e8e2-5657-a30d-b65b2943b079
-- title:
--   Sel Twist Le: mem of span
-- statement:
--   The Sel Twist Le construction uses the mem of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NlenLeLenN.lean#L70-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NlenLeLenN.lean#L70-L80

import Mathlib
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_c8.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsUnitReprOne
import Definitions.hex_a4.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationLtOneIff
import Definitions.hex_7d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalCoefficientChangeCompare
import Definitions.hex_5a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthQuotientMaximalIdealPowSmulTop
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NlenLeLenN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.PtCore
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions GlobalTheory.SelBaseChange GlobalTheory.BlochKatoBaseChangeLe
open scoped ENNReal
open GlobalTheory GlobalTheory.SelTwistLe
variable {R Γ A A' : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ]
  [AddCommGroup A] [Module R A] [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul R A]
  [AddCommGroup A'] [Module R A'] (ρ : Representation R Γ A)

theorem GlobalTheory.SelTwistLe.mem_of_span (F : H1 ρ →ₗ[R] A') (S : Set (Γ → A)) (T : Submodule R A')
    (h : ∀ c ∈ S, ∃ hc : c ∈ Z1 ρ, F (Submodule.Quotient.mk ⟨c, hc⟩) ∈ T) (x : H1 ρ)
    (hx : x ∈ ((Submodule.span R S).comap (Z1 ρ).subtype).map (Submodule.mkQ _)) : F x ∈ T := by sorry
