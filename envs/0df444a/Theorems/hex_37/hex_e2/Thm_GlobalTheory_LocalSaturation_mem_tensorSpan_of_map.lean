-- Prove2me | Theorems.hex_37.hex_e2.Thm_GlobalTheory_LocalSaturation_mem_tensorSpan_of_map
-- name    : GlobalTheory.LocalSaturation.mem_tensorSpan_of_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:33:40.743497+00:00
-- url     : https://prove2.me/theorems/37e24529-4330-556d-9a7f-72d2782f5bd4
-- title:
--   Local Saturation: mem tensor Span of map
-- statement:
--   The Local Saturation construction uses the mem tensor Span of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalConditionAboveLSaturatedOfSelmerSetup.lean#L79-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalConditionAboveLSaturatedOfSelmerSetup.lean#L79-L88

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Definitions.hex_af.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RestrictionH1MemBlochKato
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionAboveLSaturatedOfSelmerSetup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.LocalSaturation
variable {O Λ X Y : Type} [CommRing O] [CommRing Λ] (ι : O →+* Λ) (F : Submodule O (X → Y → O))
variable [IsDomain O] [IsDiscreteValuationRing O]
variable {B' B : Type} [AddCommGroup B'] [Module Λ B'] [AddCommGroup B] [Module Λ B]

theorem GlobalTheory.LocalSaturation.mem_tensorSpan_of_map (hF : ∀ (a : O) (c : X → Y → O), a ≠ 0 → a • c ∈ F → c ∈ F)
    (f : B' →ₗ[Λ] B) (hf : Function.Injective f) (φ : X → Y → B')
    (h : (fun x y => f (φ x y)) ∈ tensorSpan ι F B) : φ ∈ tensorSpan ι F B' := by sorry
