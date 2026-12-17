-- Prove2me | Theorems.hex_00.hex_37.Thm_GlobalTheory_T_norms_unit_rescaling
-- name    : GlobalTheory.T.norms_unit_rescaling
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:15:30.272477+00:00
-- url     : https://prove2.me/theorems/00379a83-f8db-5389-aac9-d9b111d0cd84
-- title:
--   T: norms unit rescaling
-- statement:
--   The T construction uses the norms unit rescaling property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormsUnitRescalingStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormsUnitRescalingStatement.lean#L10-L11

import Mathlib
import Definitions.hex_b8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsUnitRescaling
import Mathlib
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_92.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsUnitRescalingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norms_unit_rescaling : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y) (L : HermLB V.p) (f : Y.X → Y.Fn) (a : ∀ σ : F →+* ℂ, Pts Y σ → ℝ) (l : ∀ v : HeightOneSpectrum (𝓞 F), Ext v → AlgPt Y → ℝ) (c : Y.X → Y.Fn), (∀ x, UnitAt x (c x)) → Norms V L f a l → Norms V L (fun x => c x * f x) (fun σ y => Real.log ‖ratVal (c (under y)) y‖ + a σ y) (fun v e y => Real.log (e.w (valAt y.1 (c (below y.1)))) + l v e y) := by sorry
