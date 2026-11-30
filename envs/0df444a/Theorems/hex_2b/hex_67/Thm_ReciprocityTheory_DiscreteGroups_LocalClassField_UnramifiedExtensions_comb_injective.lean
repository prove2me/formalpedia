-- Prove2me | Theorems.hex_2b.hex_67.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_UnramifiedExtensions_comb_injective
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.UnramifiedExtensions.comb_injective
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:52:42.296295+00:00
-- url     : https://prove2.me/theorems/2b678691-8cba-48e1-8c56-8a25a55b093a
-- title:
--   Unramified Extensions: comb injective
-- statement:
--   The Unramified Extensions construction uses the comb injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/UnrExtB.lean#L79-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/UnrExtB.lean#L79-L89

import Definitions.hex_7a.hex_df.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrExtA
import Definitions.hex_e6.hex_29.Def_Lemmata_GeneralBFactUpperTerForm_Imports
import Definitions.hex_4e.hex_51.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrExtB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
open ReciprocityTheory.DiscreteGroups.LocalClassField.UnramifiedExtensions
variable {p} {K}

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.UnramifiedExtensions.comb_injective {L : IntermediateField ℚ_[p] (PadicAlgCl p)} (hKL : K ≤ L) {ι : Type} [Fintype ι]
    (ω : ι → Obar p) (hL : ∀ j, (ω j : PadicAlgCl p) ∈ L)
    (hω : LinearIndependent (resK p K) (fun i => IsLocalRing.residue (Obar p) (ω i))) :
    Function.Injective (comb hKL ω hL) := by sorry
