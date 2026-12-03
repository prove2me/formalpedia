-- Prove2me | Theorems.hex_0f.hex_eb.Thm_Formalism_MainNotions_N_K_vOne_spec
-- name    : Formalism.MainNotions.N.K.vOne_spec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:36:17.18956+00:00
-- url     : https://prove2.me/theorems/0feb1983-bf62-5815-9a2b-b7320ea42cf9
-- title:
--   K: v One spec
-- statement:
--   The K construction uses the v One spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/RankReductionIdempotentOne.lean#L97-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/RankReductionIdempotentOne.lean#L97-L108

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Finset Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.SF
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {A : Type} [Ring A] [Algebra O A]
  {n : Type} [Fintype n] [DecidableEq n]

theorem Formalism.MainNotions.N.K.vOne_spec (ρ : A →ₐ[O] Matrix n n O) (e₁ : A) (h : SurjectionRankOneIdempotent O A n ρ.toRingHom e₁) :
    (∀ (a : A) v x, tensM O n ρ.toRingHom (a • v) x = a • tensM O n ρ.toRingHom v x) ∧
    (∀ m : LatQ O n ρ.toRingHom, e₁ • m = m → ∃ x, m = tensM O n ρ.toRingHom (vOne ρ e₁ h) x) ∧
    (∀ (a : A) v, iLM O n ρ.toRingHom (a • v) = a • iLM O n ρ.toRingHom v) ∧
    (∀ (a : A) v, qVM O n ρ.toRingHom (a • v) = a • qVM O n ρ.toRingHom v) ∧
    (∀ v (x : FractionRing O), tensM O n ρ.toRingHom v (Submodule.Quotient.mk x) =
      qVM O n ρ.toRingHom (x • iLM O n ρ.toRingHom v)) ∧
    Function.Injective (iLM O n ρ.toRingHom) ∧ Function.Surjective (qVM O n ρ.toRingHom) ∧
    LinearMap.ker (qVM O n ρ.toRingHom) = LinearMap.range (iLM O n ρ.toRingHom) ∧
    (∀ v : LatM O (FractionRing O) n ρ.toRingHom, ∃ c : O, c ≠ 0 ∧ c • v ∈ LinearMap.range (iLM O n ρ.toRingHom)) ∧
    e₁ • vOne ρ e₁ h = vOne ρ e₁ h ∧ (∀ v : LatM O O n ρ.toRingHom, ∃ c : A, (c * e₁) • vOne ρ e₁ h = v) := by sorry
