-- Prove2me | Theorems.hex_26.hex_3f.Thm_GlobalTheory_CompanionTheory_SphTheta_char_eq_one
-- name    : GlobalTheory.CompanionTheory.SphTheta.char_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:22:36.396405+00:00
-- url     : https://prove2.me/theorems/263f287d-c2e6-5402-8eab-dbc81bcfc8d6
-- title:
--   Sph Theta: char eq one
-- statement:
--   The Sph Theta construction uses the char eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalSplitOfPointwise.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalSplitOfPointwise.lean#L67-L70

import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_63.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalSplitOfPointwise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.SphTheta.char_eq_one {c : Fˣ →* ℂˣ} (hc : IsUnramifiedChar c) {u : Fˣ}
    (hu : modulus (u : F) = 1) : ((c u : ℂˣ) : ℂ) = 1 := by sorry
