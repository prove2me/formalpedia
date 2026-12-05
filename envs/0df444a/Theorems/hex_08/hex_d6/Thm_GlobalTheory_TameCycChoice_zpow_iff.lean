-- Prove2me | Theorems.hex_08.hex_d6.Thm_GlobalTheory_TameCycChoice_zpow_iff
-- name    : GlobalTheory.TameCycChoice.zpow_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:39:14.596733+00:00
-- url     : https://prove2.me/theorems/08d6f289-c8b3-543e-b24f-61bbed11abb6
-- title:
--   Tame Cyc Choice: zpow iff
-- statement:
--   The Tame Cyc Choice construction uses the zpow iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemZpowersOfTameGen.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemZpowersOfTameGen.lean#L9-L13

import Mathlib
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedOfPowFixed
import Definitions.hex_d5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemZpowersOfTameGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.PtCore
open GlobalTheory GlobalTheory.TameCycChoice

theorem GlobalTheory.TameCycChoice.zpow_iff {Γ L A F : Type} [Group Γ] [Field L] [CommRing A] [Field F] (e : L →+* F) (j : A →+* F)
    (hj : Function.Injective j) (ψ₀ : Γ →* Lˣ) (ψ : Γ →* Aˣ)
    (h : ∀ g, e ((ψ₀ g : Lˣ) : L) = j ((ψ g : Aˣ) : A)) (σ γ : Γ) (m : ℤ) :
    ψ σ = ψ γ ^ m ↔ ψ₀ σ = ψ₀ γ ^ m := by sorry
