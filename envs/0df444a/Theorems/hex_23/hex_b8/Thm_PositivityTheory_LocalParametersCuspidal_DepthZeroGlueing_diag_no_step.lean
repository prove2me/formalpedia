-- Prove2me | Theorems.hex_23.hex_b8.Thm_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_diag_no_step
-- name    : PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing.diag_no_step
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:44:37.040151+00:00
-- url     : https://prove2.me/theorems/23b8483a-897a-57c1-af74-4a0dfed448b0
-- title:
--   Depth Zero Glueing: diag no step
-- statement:
--   The Depth Zero Glueing construction uses the diag no step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DepthZeroCuspidal/SuperDiagUSingle.lean#L410-L500
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DepthZeroCuspidal/SuperDiagUSingle.lean#L410-L500

import Mathlib
import Definitions.hex_bd.hex_2c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroCuspidalLL_1bce63c678141676
import Definitions.hex_1c.hex_6c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_IsLevelOne
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Definitions.hex_ad.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EmbedsLevelZeroDepthZero
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_62.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_SuperDiagUSingle
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Whittaker
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.LocalParametersCuspidal PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing.diag_no_step {M : ℕ} (π : IrrRep (GL (Fin (M + 1)) k)) (hπ : IsCuspidal π.ρ) {ψ : AddChar k Circle}
    (hψ : IsLevelOne ψ) {l : Module.Dual ℂ π.V} (hl : IsFunctional ψ π.ρ l) {w : π.V}
    (hw : w ∈ fixed π.ρ (KOne k (Fin (M + 1)))) (τ : Fin (M + 1) → kˣ)
    (hmono : Monotone fun a => valuation k (τ a : k)) (p : Fin M)
    (hp : valuation k (τ p.castSucc : k) < valuation k (τ p.succ : k)) :
    l (π.ρ (GroundTheory.Automorphic.Iwasawa.diagGL k (M + 1) τ) w) = 0 := by sorry
