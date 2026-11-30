-- Prove2me | Theorems.hex_1b.hex_43.Thm_GlobalTheory_FiniteColim_eventually_finite_baseChange
-- name    : GlobalTheory.FiniteColim.eventually_finite_baseChange
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:48:07.147818+00:00
-- url     : https://prove2.me/theorems/1b438c61-6663-52dc-a9c8-e32608355849
-- title:
--   Finite Colim: eventually finite base Change
-- statement:
--   The Finite Colim construction uses the eventually finite base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyFiniteBaseChangeFilteredColimit.lean#L157-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyFiniteBaseChangeFilteredColimit.lean#L157-L248

import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_fc.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyFiniteBaseChangeFilteredColimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FiniteColim
open MvPolynomial

theorem GlobalTheory.FiniteColim.eventually_finite_baseChange : ∀ (J : Type) [SmallCategory J] [IsFiltered J]
    (F : J ⥤ CommRingCat.{0}) (c : Cocone F),
    IsColimit c → ∀ (j : J) (A : Type) [CommRing A] [Algebra (F.obj j) A]
    [Algebra.FinitePresentation (F.obj j) A],
    (letI : Algebra (F.obj j) c.pt := (c.ι.app j).hom.toAlgebra;
      Module.Finite c.pt (c.pt ⊗[F.obj j] A)) →
    ∃ (k₀ : J) (f₀ : j ⟶ k₀), ∀ (k : J) (f : k₀ ⟶ k),
      letI : Algebra (F.obj j) (F.obj k) := (F.map (f₀ ≫ f)).hom.toAlgebra;
      Module.Finite (F.obj k) (F.obj k ⊗[F.obj j] A) := by sorry
