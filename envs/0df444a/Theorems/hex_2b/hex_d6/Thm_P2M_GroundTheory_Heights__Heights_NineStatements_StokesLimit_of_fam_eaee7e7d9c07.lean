-- Prove2me | Theorems.hex_2b.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_StokesLimit_of_fam_eaee7e7d9c07
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_StokesLimit_of_fam_eaee7e7d9c07
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:26:21.56544+00:00
-- url     : https://prove2.me/theorems/2bd605dd-e617-55b5-bd5e-1b6f0eead1e1
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Stokes Limit of fam eaee7e7d9c07: P2 M Ground Theory Heights  Heights Nine Statements Stokes Limit of fam eaee7e7d9c07
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Stokes Limit of fam eaee7e7d9c07 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Stokes Limit of fam eaee7e7d9c07 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CuspFamily.lean#L272-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CuspFamily.lean#L272-L276

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c8.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CuspData
import Definitions.hex_c1.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CuspFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
attribute [instance] CuspFamily.fintype CuspFamily.commRing CuspFamily.addCommGroup CuspFamily.module
variable [DecidableEq Ψ] {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_StokesLimit_of_fam_eaee7e7d9c07 (h : StokesLimitFam.Statement) (X : ComponentSetting D O Lt) (hXo : D.Xo.Nonempty) (B : ℕ)
    (a : ℝ) (hII : IsIntersectionSystem II) (hB : 4 * D.f + 2 ≤ B) (hlim : ArLimExists X.H X.S B)
    (hyp : StokesLimit.Hyp X B a) :
    ((D.n + 1 : ℕ) : ℝ) * (a - meanU X.H X.Cd / 2) * degMu X.H ≤ arLim X.H X.S B := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«StokesLimit».«of_fam» := P2M_GroundTheory_Heights__Heights_NineStatements_StokesLimit_of_fam_eaee7e7d9c07
