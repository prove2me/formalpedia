-- Prove2me | Theorems.hex_3f.hex_a4.Thm_GlobalTheory_CompanionTheory_SphTheta_sphJ_congr
-- name    : GlobalTheory.CompanionTheory.SphTheta.sphJ_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:23:45.726635+00:00
-- url     : https://prove2.me/theorems/3fa40616-bdad-55e9-8d80-82a1d63089af
-- title:
--   Sph Theta: sph J congr
-- statement:
--   The Sph Theta construction uses the sph J congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalSplitOfPointwise.lean#L75-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalSplitOfPointwise.lean#L75-L81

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

theorem GlobalTheory.CompanionTheory.SphTheta.sphJ_congr (c₁ c₂ : Fˣ →* ℂˣ) {D D' m m' : F} (hD : modulus D = modulus D')
    (hm : modulus m = modulus m') : sphJ c₁ c₂ D m = sphJ c₁ c₂ D' m' := by sorry
