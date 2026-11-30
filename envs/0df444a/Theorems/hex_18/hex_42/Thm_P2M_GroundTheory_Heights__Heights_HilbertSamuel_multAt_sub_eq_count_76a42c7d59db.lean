-- Prove2me | Theorems.hex_18.hex_42.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_multAt_sub_eq_count_76a42c7d59db
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_multAt_sub_eq_count_76a42c7d59db
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:30:19.022952+00:00
-- url     : https://prove2.me/theorems/18420a53-4083-53c9-913e-739ee1d81171
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel mult At sub eq count 76a42c7d59db: P2 M Ground Theory Heights  Heights Hilbert Samuel mult At sub eq count 76a42c7d59db
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel mult At sub eq count 76a42c7d59db construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel mult At sub eq count 76a42c7d59db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PModulePieceHilbertChain.lean#L264-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PModulePieceHilbertChain.lean#L264-L287

import Mathlib
import Definitions.hex_08.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_TwoBlockModule
import Definitions.hex_fd.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ExistsMPrimeFiltration
import Definitions.hex_0b.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PModulePieceHilbertChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_multAt_sub_eq_count_76a42c7d59db {J₁ J₂ : Ideal (MRing ι)} (hJ₁ : IsMultiHomogIdeal J₁) (hle : J₂ ≤ J₁)
    {N : ℕ} {F : Fin (N + 1) → Ideal (MRing ι)} {f : Fin N → MRing ι} {q : Fin N → Ideal (MRing ι)}
    (h0 : F 0 = J₂) (hlast : F (Fin.last N) = J₁)
    (hj : ∀ j : Fin N, F j.succ = F j.castSucc ⊔ Ideal.span {f j} ∧ (q j).IsPrime ∧
      ∀ g, g ∈ q j ↔ g * f j ∈ F j.castSucc)
    {W : Ideal (MRing ι)} (hW : W ∈ J₂.minimalPrimes) :
    ((multAt J₂ W : ℕ) : ℤ) - (multAt J₁ W : ℕ) = ∑ j, if q j = W then 1 else 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«multAt_sub_eq_count» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_multAt_sub_eq_count_76a42c7d59db
