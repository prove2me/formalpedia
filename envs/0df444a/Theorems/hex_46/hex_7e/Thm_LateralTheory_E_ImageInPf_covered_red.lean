-- Prove2me | Theorems.hex_46.hex_7e.Thm_LateralTheory_E_ImageInPf_covered_red
-- name    : LateralTheory.E.ImageInPf.covered_red
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:25:16.338183+00:00
-- url     : https://prove2.me/theorems/467e51eb-0a07-5166-8575-171a6a1247b9
-- title:
--   Image In Pf: covered red
-- statement:
--   The Image In Pf construction uses the covered red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ImageInPf.lean#L100-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ImageInPf.lean#L100-L162

import Definitions.hex_f5.hex_9a.Def_Development_EtaleCohomology_EtaleSheaves_IsClosedImmersionOfCover
import Definitions.hex_b0.hex_79.Def_Development_EtaleCohomology_EtaleSheaves_ImageInPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open LateralTheory LateralTheory.E LateralTheory.E.ImageInPf

theorem LateralTheory.E.ImageInPf.covered_red {S X₁ : Scheme.{0}} [IsReduced X₁] (p₁ : X₁ ⟶ S)
  (n : ℕ) (U : Fin n → X₁.Opens) (Pj : Fin n → Scheme.{0}) (qj : ∀ j, Pj j ⟶ S) (W : ∀ j, (Pj j).Opens)
    (e : ∀ j, (U j).toScheme ⟶ (W j).toScheme) (P : Scheme.{0}) (q : P ⟶ S) (π : ∀ j, P ⟶ Pj j)
    (hcov : ∀ x : X₁, ∃ j, x ∈ U j) (hsep : ∀ j, IsSeparated (qj j))
    (hc : ∀ j, e j ≫ (W j).ι ≫ qj j = (U j).ι ≫ p₁) (hπ : ∀ j, π j ≫ qj j = q)
    (V : X₁.Opens) (hV : ∀ j, V ≤ U j) (γ : V.toScheme ⟶ pullback p₁ q)
    (hγ1 : γ ≫ pullback.fst p₁ q = V.ι)
    (hγ2 : ∀ j, γ ≫ pullback.snd p₁ q ≫ π j = X₁.homOfLE (hV j) ≫ e j ≫ (W j).ι) :
      Set.range (γ.imageι ≫ pullback.snd p₁ q) ⊆ ⋃ j, ((π j ⁻¹ᵁ W j : P.Opens) : Set P) := by sorry
