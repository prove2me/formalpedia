-- Prove2me | Theorems.hex_2b.hex_c6.Thm_GlobalTheory_ParHecke_esymm_map_mul_const
-- name    : GlobalTheory.ParHecke.esymm_map_mul_const
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:42:07.244562+00:00
-- url     : https://prove2.me/theorems/2bc66888-e528-5272-b4f4-09591c31e818
-- title:
--   Par Hecke: esymm map mul const
-- statement:
--   The Par Hecke construction uses the esymm map mul const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ParahoricHeckeGenericEigenvalueMapMul.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ParahoricHeckeGenericEigenvalueMapMul.lean#L8-L16

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_80.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SupportParahoricBiTransformingDoubleCosets
import Definitions.hex_5b.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricHeckeGenericEigenvalueMapMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
open GlobalTheory GlobalTheory.ParHecke

theorem GlobalTheory.ParHecke.esymm_map_mul_const (s : Multiset ℂ) (c : ℂ) (n : ℕ) :
    (s.map (· * c)).esymm n = c ^ n * s.esymm n := by sorry
