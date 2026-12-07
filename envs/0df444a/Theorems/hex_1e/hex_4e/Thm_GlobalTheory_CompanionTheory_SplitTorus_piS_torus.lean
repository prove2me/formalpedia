-- Prove2me | Theorems.hex_1e.hex_4e.Thm_GlobalTheory_CompanionTheory_SplitTorus_piS_torus
-- name    : GlobalTheory.CompanionTheory.SplitTorus.piS_torus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:49:02.124192+00:00
-- url     : https://prove2.me/theorems/1e4e78e9-7054-516c-b285-8ee414317370
-- title:
--   Split Torus: pi S torus
-- statement:
--   The Split Torus construction uses the pi S torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitWeilActionTorusEquivariant.lean#L67-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitWeilActionTorusEquivariant.lean#L67-L74

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_38.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedRepresentationHypothesis
import Definitions.hex_11.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionTorusEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section

theorem GlobalTheory.CompanionTheory.SplitTorus.piS_torus : GL2LocalData.ForES fun F _ _ _ _ _ _ _ χ => ∀ (c₁ : Fˣ →* ℂˣ) (g : GL (Fin 2) F) (Φ : F × F → ℂ) (τ : Fˣ) (x : F × F),
  GL2LocalData.piS χ c₁ g (fun y => Φ (y * ((τ : F), ((τ⁻¹ : Fˣ) : F)))) x = GL2LocalData.piS χ c₁ g Φ (x * ((τ : F), ((τ⁻¹ : Fˣ) : F))) := by sorry
