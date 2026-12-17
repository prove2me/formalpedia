-- Prove2me | Theorems.hex_28.hex_b4.Thm_GlobalTheory_T_combination_metric_local_expansion
-- name    : GlobalTheory.T.combination_metric_local_expansion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:57:51.206151+00:00
-- url     : https://prove2.me/theorems/28b46674-ecbc-52d2-bb11-59dc43b730f4
-- title:
--   T: combination metric local expansion
-- statement:
--   The T construction uses the combination metric local expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CombinationMetricLocalExpansionStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CombinationMetricLocalExpansionStatement.lean#L13-L14

import Mathlib
import Definitions.hex_4a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombinationMetricLocalExpansion
import Mathlib
import Definitions.hex_26.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianLineBundleInduced
import Definitions.hex_2a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MSmoothAndSemiPosIff
import Definitions.hex_d4.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetWeightIsCInfOfPotential
import Definitions.hex_08.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAdelicMetricDivisorRelation
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtOfDivisorRelation
import Definitions.hex_2e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombinedMetricLocalPotentialExists
import Definitions.hex_f5.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombinationMetricLocalExpansionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.combination_metric_local_expansion : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (Mb : Adl (cxSt F) Y) (ι : Type) [Fintype ι] (ρ : ι → Adl (cxSt F) Y) (t : ι → ℝ) (g : ∀ σ : F →+* ℂ, Pts Y σ → ℝ), GlobalTheory.Mean4O.IsComb Mb ρ t g → (∀ i σ, (cxSt F).mSmooth Y σ (ρ i).D ((ρ i).m σ)) → ∀ σ (z0 : Pts Y σ), ∃ (c K aM : ℝ) (a : ι → ℝ) (U fM : Y.Fn) (f : ι → Y.Fn), c ≠ 0 ∧ UnitAt (under z0) U ∧ Mb.D.GeneratesAt (under z0) fM ∧ (∀ i, (ρ i).D.GeneratesAt (under z0) (f i)) ∧ ∀ᶠ z in nhds z0, c * g σ z = Real.log (‖ratVal U z‖ ^ 2) + ∑ i, a i * lnN ((ρ i).m σ) (f i) z + aM * lnN (Mb.m σ) fM z + K := by sorry
