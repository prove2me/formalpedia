-- Prove2me | Theorems.hex_00.hex_41.Thm_GlobalTheory_Mem_R3_Rw_Second_exists_ext_twisted_places
-- name    : GlobalTheory.Mem.R3.Rw.Second.exists_ext_twisted_places
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T07:27:48.24322+00:00
-- url     : https://prove2.me/theorems/0041741a-1671-5601-8ebb-47511dc76292
-- title:
--   Second: exists ext twisted places
-- statement:
--   The Second construction uses the exists ext twisted places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsExtTwistedPlaces.lean#L82-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsExtTwistedPlaces.lean#L82-L112

import Mathlib
import Definitions.hex_5f.hex_86.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoefAEqOfHeq
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_88.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsBIffCoreB
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGIsStatement
import Definitions.hex_89.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonzeroForcedContentPlacesAgreeOverEnlargement
import Definitions.hex_0f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AuxiliaryPlacesEqUnionThreeParts
import Definitions.hex_9b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PlacesOverConjPrimes
import Definitions.hex_43.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MapMemSpanImage
import Definitions.hex_f0.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NontrivialReferenceForms
import Definitions.hex_8c.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsDivStage
import Definitions.hex_b5.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSStageTrue
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
import Definitions.hex_d0.hex_61.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemLevelOfLocalDepth
import Definitions.hex_0a.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeBelow
import Definitions.hex_59.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtTwistedPlaces
import Theorems.hex_66.hex_67.Thm_PI_UnitaryGroupMassFormula_UJClassMass_resChar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Rw.Second

theorem GlobalTheory.Mem.R3.Rw.Second.exists_ext_twisted_places : GlobalTheory.Published.GreenCuspidal → DatExt → StepW Pinned fun K B' f' T' w' => ∀ (B : Base) (f : Fr B.toPre) (T : TwDat B) (w : ColW B f T), Enl B B' → HEq f' f → Pinned K B f T w → HEq w'.px w.px → T'.pl = T.pl → ∀ (Z : w.Lt) (hX : B.fields.Ok) (Wt : Set B.places.Pl) (z : Dat (w.st Z) w.I hX T Wt), GrpTrue Z.N f → GrpAt (w.st Z) w.I → DV.KapDef (w.D Z) → Fine z → HoldsL z.R z.F → Wt = z.W1 (F0K K.s (w.D Z)) → (∀ v ∈ Wt, B.places.resChar v ∈ T.pl) → (∀ (Z' : w'.Lt) v', (∀ v, Below (w.D Z) (w'.D Z') v v' → v ∉ Wt) → T'.psi v' = 1) → ∃ (Z' : w'.Lt) (hX' : B'.fields.Ok) (z' : Dat (w'.st Z') w'.I hX' T' {v | B'.places.resChar v ∈ T'.pl}), GIs2 K w' Z'.G ∧ GrpTrue Z'.N f' ∧ GrpAt (w'.st Z') w'.I ∧ DV.KapDef (w'.D Z') ∧ Fine z' ∧ (∀ v ∈ z'.W1 (F0K K.s (w'.D Z')), B'.places.resChar v ∈ T'.pl) ∧ (∀ v, v ∉ z'.W1 (F0K K.s (w'.D Z')) → T'.psi v = 1) ∧ Ext z z' ∧ ∀ v v', Below (w.D Z) (w'.D Z') v v' → (v ∈ Wt ↔ v' ∈ z'.W1 (F0K K.s (w'.D Z'))) := by sorry
