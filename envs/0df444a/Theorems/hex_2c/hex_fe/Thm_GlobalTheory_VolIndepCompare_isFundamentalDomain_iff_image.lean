-- Prove2me | Theorems.hex_2c.hex_fe.Thm_GlobalTheory_VolIndepCompare_isFundamentalDomain_iff_image
-- name    : GlobalTheory.VolIndepCompare.isFundamentalDomain_iff_image
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:19:26.696059+00:00
-- url     : https://prove2.me/theorems/2cfe19cd-3bb9-5044-94d8-75999b9b81b7
-- title:
--   Vol Indep Compare: is Fundamental Domain iff image
-- statement:
--   The Vol Indep Compare construction uses the is Fundamental Domain iff image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsFundamentalDomainIffImageHA.lean#L13-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsFundamentalDomainIffImageHA.lean#L13-L39

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_5a.hex_1d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignatureLatticeIndependence
import Definitions.hex_76.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IsometryTransportFrames
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFundamentalDomainIffImageHA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VolIndepCompare
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open scoped TensorProduct

theorem GlobalTheory.VolIndepCompare.isFundamentalDomain_iff_image {G₁ G₂ : Type} [Group G₁] [Group G₂] [MeasurableSpace G₁]
    [MeasurableSpace G₂] (φ : G₁ ≃* G₂) (hφ : Measurable φ) (hφ' : Measurable φ.symm)
    (Γ₁ : Subgroup G₁) (Γ₂ : Subgroup G₂) (hΓ : ∀ h, h ∈ Γ₁ ↔ φ h ∈ Γ₂) (μ : Measure G₁) (𝓕 : Set G₁) :
    IsFundamentalDomain Γ₁ 𝓕 μ ↔ IsFundamentalDomain Γ₂ (φ '' 𝓕) (μ.map φ) := by sorry
