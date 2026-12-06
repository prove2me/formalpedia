-- Prove2me | Theorems.hex_41.hex_c8.Thm_GlobalTheory_HeckeDatumExists_exists_isDC_levG
-- name    : GlobalTheory.HeckeDatumExists.exists_isDC_levG
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:20:00.186483+00:00
-- url     : https://prove2.me/theorems/41c87d4c-9e44-5159-a6e4-54fa6dd9c7bf
-- title:
--   Hecke Datum Exists: exists is DC lev G
-- statement:
--   The Hecke Datum Exists construction uses the exists is DC lev G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsHeckeDatum.lean#L28-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsHeckeDatum.lean#L28-L39

import Mathlib
import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_d6.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuumHeckeIdentitySplitPlace
import Definitions.hex_7f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForallExistsTransfer
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_05.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_HeckePin
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_9b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsHeckeDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HeckeDatumExists
variable {D : D7}

theorem GlobalTheory.HeckeDatumExists.exists_isDC_levG (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (L : LevDat D.host.E ℂ V.rank) {α : GA D V}
    (hα : α ∈ GfC V) : ∃ R : Finset (GA D V), Bridge.IsDC (Lev.levG V β L) α R := by sorry
