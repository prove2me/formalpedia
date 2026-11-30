-- Prove2me | Theorems.hex_47.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Descend_genFibre_of_field_point
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.Descend.genFibre_of_field_point
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:05:07.734326+00:00
-- url     : https://prove2.me/theorems/47a8c462-cd4a-4aae-b474-28fe4d2ea378
-- title:
--   Descend: gen Fibre of field point
-- statement:
--   The Descend construction uses the gen Fibre of field point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProperModelGenericFibreCompare.lean#L88-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProperModelGenericFibreCompare.lean#L88-L129

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_fc.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueSection
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_1b.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineLatticeGenericSectionsStatement
import Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgClosedTensorIsDomainStatement
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_3c.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperModelGenericFibreCompare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat TensorProduct
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Descend
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC

theorem GlobalTheory.CompanionTheory.Ar.Flat.Descend.genFibre_of_field_point (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
    (O : Type) [CommRing O] [IsDomain O] [Algebra O Ω] (s : X ⟶ Spec (CommRingCat.of O))
    (h1 : ξ ≫ s = Spec.map (CommRingCat.ofHom (algebraMap O Ω)))
    (X' : Scheme.{0}) (C : Type) [Field C] [Algebra O C] (s' : X' ⟶ Spec (CommRingCat.of C)) (f : X' ⟶ X)
    (hC : Function.Injective (algebraMap O C))
    (hw : f ≫ s = s' ≫ Spec.map (CommRingCat.ofHom (algebraMap O C)))
    (q' : X') (h : genPt ξ ⤳ f q') : (⟨f q', h⟩ : Cpt ξ) ∈ genFibre O ξ := by sorry
