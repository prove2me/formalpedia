-- Prove2me | Theorems.hex_45.hex_48.Thm_GlobalTheory_CompanionTheory_QuotUnfold_tsum_indicator_eq
-- name    : GlobalTheory.CompanionTheory.QuotUnfold.tsum_indicator_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:50:36.295966+00:00
-- url     : https://prove2.me/theorems/454897a2-f500-44da-8c8b-276ae87b499c
-- title:
--   Quot Unfold: tsum indicator eq
-- statement:
--   The Quot Unfold construction uses the tsum indicator eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralTsumEnormNeTop.lean#L158-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralTsumEnormNeTop.lean#L158-L165

import Mathlib
import Definitions.hex_86.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_InvTransposeGLInvTransposeGL
import Definitions.hex_a1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNonnegNormaliserEq
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Pointwise
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotUnfold
variable {G : Type*} [Group G] {Γ Γ₀ : Subgroup G} {D : Set G}

theorem GlobalTheory.CompanionTheory.QuotUnfold.tsum_indicator_eq {M : Type*} [AddCommMonoid M] [TopologicalSpace M] [T2Space M]
    (hle : Γ₀ ≤ Γ) (hD : ∀ g : G, ∃! h : Γ₀, (h : G) * g ∈ D) (f : G → M)
    (hf : ∀ h ∈ Γ₀, ∀ g, f (h * g) = f g) (y : G) :
    ∑' s : Γ₀.subgroupOf Γ, D.indicator f (((s : Γ) : G) * y) = f y := by sorry
