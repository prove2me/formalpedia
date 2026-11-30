-- Prove2me | Theorems.hex_07.hex_95.Thm_GlobalTheory_T_zonalInt_one_eq_one_of_isBorelSph
-- name    : GlobalTheory.T.zonalInt_one_eq_one_of_isBorelSph
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:54:46.580112+00:00
-- url     : https://prove2.me/theorems/07952778-cbaf-484b-bd16-13e51a8bcf45
-- title:
--   T: zonal Int one eq one of is Borel Sph
-- statement:
--   The T construction uses the zonal Int one eq one of is Borel Sph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ZonalIntOneEqOneStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ZonalIntOneEqOneStatement.lean#L7-L8

import Mathlib
import Definitions.hex_cd.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ZonalIntOneEqOne
import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_f9.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ZonalIntOneEqOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.zonalInt_one_eq_one_of_isBorelSph : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (N : ℕ) [MeasurableSpace (GL (Fin N) k)] [BorelSpace (GL (Fin N) k)] (μK : Measure (GL (Fin N) k)) [μK.IsHaarMeasure], μK (KO k (Fin N)) = 1 → ∀ (γ : Fin N → ℂ) (ψ : GL (Fin N) k → ℂ), IsBorelSph k γ ψ → zonalInt μK ψ 1 = 1 := by sorry
