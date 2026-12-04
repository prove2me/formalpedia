-- Prove2me | Theorems.hex_16.hex_5d.Thm_GlobalTheory_OffPartLattice_actO_mem_latO_of
-- name    : GlobalTheory.OffPartLattice.actO_mem_latO_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:00:38.457889+00:00
-- url     : https://prove2.me/theorems/165d29d1-b939-5727-9680-5d657c9c2062
-- title:
--   Off Part Lattice: act O mem lat O of
-- statement:
--   The Off Part Lattice construction uses the act O mem lat O of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OffPlacesPartMovedLevelKeepsStandardHomLattice.lean#L133-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OffPlacesPartMovedLevelKeepsStandardHomLattice.lean#L133-L151

import Mathlib
import Definitions.hex_37.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmulMtCutPartCompl
import Definitions.hex_30.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeStabilizerOfLocalIntegralInBasis
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OffPlacesPartMovedLevelKeepsStandardHomLattice
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.OffPartLattice
open GlobalTheory.StdFrames Matrix
variable {D : D7}

theorem GlobalTheory.OffPartLattice.actO_mem_latO_of (S T : HSp D) (g : GA D S) (h : GA D T)
    (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E))
    (hg : ∀ x ∈ Formalism.L2.Herm.hatL (F := D.host.F) ΛS, (mt S g).map (toEAf D) *ᵥ x ∈ Formalism.L2.Herm.hatL (F := D.host.F) ΛS)
    (hh : ∀ x ∈ Formalism.L2.Herm.hatL (F := D.host.F) ΛT, (mt T h).map (toEAf D) *ᵥ x ∈ Formalism.L2.Herm.hatL (F := D.host.F) ΛT)
    (u : WO S T)
    (hu : u ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True) :
    actO S T g h u ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True := by sorry
