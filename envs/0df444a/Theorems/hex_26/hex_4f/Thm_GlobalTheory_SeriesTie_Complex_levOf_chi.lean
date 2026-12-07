-- Prove2me | Theorems.hex_26.hex_4f.Thm_GlobalTheory_SeriesTie_Complex_levOf_chi
-- name    : GlobalTheory.SeriesTie.Complex.levOf_chi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:34:59.119042+00:00
-- url     : https://prove2.me/theorems/264fd2ab-8d93-5afa-8fd9-97ec556c0a75
-- title:
--   Complex: lev Of chi
-- statement:
--   The Complex construction uses the lev Of chi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSetup.lean#L48-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSetup.lean#L48-L54

import Mathlib
import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_f7.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsClassSystem
import Definitions.hex_ba.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChangeOfSplittingPair
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_a4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniversalAnticyclotomicCharacterLaws
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_a4.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLadicCoefficientFieldEmbeddingsComplexStatement
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCastMemUnder
import Definitions.hex_75.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugatePlacesDistinct
import Definitions.hex_34.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGoodFrameRealisationStatement
import Definitions.hex_89.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftBaseDataIsGoodTwistStatement
import Definitions.hex_e7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeilRepGoodTwistStatement
import Definitions.hex_c5.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ArtinTwistingCharacterDeltaGoodStatement
import Definitions.hex_b7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypePlacesTwistPlacesGoodPositionStatement
import Definitions.hex_a3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistingCharacterLadicGaloisCharacterEqHeckeStatement
import Definitions.hex_ef.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypePlacesMemPlacesOverGeneratorsStatement
import Definitions.hex_a9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSetup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.IndefR.Links
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab toAb IsGlobalArtin)
open Formalism.L2.Host (embLL0)
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeriesTie GlobalTheory.SeriesTie.Complex
variable {D : D7}

theorem GlobalTheory.SeriesTie.Complex.levOf_chi {G H : Type} [Group G] [Group H] (eG : G ≃* H) (U : Subgroup G) (χ : U →* ℂˣ) (u : U)
    (hu : eG u ∈ (levOf eG U χ).1) : (levOf eG U χ).2 ⟨eG u, hu⟩ = χ u := by sorry
