-- Prove2me | Theorems.hex_3a.hex_f5.Thm_P2M_GlobalTheory_CompanionTheory_MixZ_Holo_differentiableOn_eval__e1bef7c23b43
-- name    : P2M_GlobalTheory_CompanionTheory_MixZ_Holo_differentiableOn_eval__e1bef7c23b43
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:23:25.840209+00:00
-- url     : https://prove2.me/theorems/3af51194-9e8c-550a-8e8f-5b0b6590cc19
-- title:
--   P2 M Global Theory Companion Theory Mix Z Holo differentiable On eval  e1bef7c23b43: P2 M Global Theory Companion Theory Mix Z Holo differentiable On eval  e1bef7c23b43
-- statement:
--   The P2 M Global Theory Companion Theory Mix Z Holo differentiable On eval  e1bef7c23b43 construction uses the P2 M Global Theory Companion Theory Mix Z Holo differentiable On eval  e1bef7c23b43 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicLiftGivesHolomorphicSection.lean#L192-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicLiftGivesHolomorphicSection.lean#L192-L198

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_24.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueComplexPointUnder
import Definitions.hex_2e.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HolomorphicLiftGivesHolomorphicSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.Points GlobalTheory.ChartGlue
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ
open ReciprocityTheory.ChartRestriction.G.Geo (mcPts IsMultiHomog SameOrbit)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ GlobalTheory.CompanionTheory.MixZ.Holo
variable {m : ℕ} {n : Fin (m + 1) → ℕ}

theorem P2M_GlobalTheory_CompanionTheory_MixZ_Holo_differentiableOn_eval__e1bef7c23b43 {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {T : Set E} {g : E → ι → ℂ}
    (hg : ∀ q, DifferentiableOn ℂ (fun v => g v q) T) (P : MvPolynomial ι ℤ) :
    DifferentiableOn ℂ (fun v => eval₂Hom (Int.castRingHom ℂ) (g v) P) T := by sorry

alias «GlobalTheory».«CompanionTheory».«MixZ».«Holo».«differentiableOn_eval₂» := P2M_GlobalTheory_CompanionTheory_MixZ_Holo_differentiableOn_eval__e1bef7c23b43
