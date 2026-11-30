-- Prove2me | Theorems.hex_00.hex_7a.Thm_GlobalTheory_AnPer_Charts_exists_primitive_of_rich
-- name    : GlobalTheory.AnPer.Charts.exists_primitive_of_rich
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:10:56.953662+00:00
-- url     : https://prove2.me/theorems/007afc8d-da29-5fa1-b7a6-232d5baee8ff
-- title:
--   Charts: exists primitive of rich
-- statement:
--   The Charts construction uses the exists primitive of rich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimitiveCechPoincareRichCharts.lean#L167-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimitiveCechPoincareRichCharts.lean#L167-L289

import Mathlib
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_00.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechPrimitiveBoxSegment
import Definitions.hex_06.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveCechPoincareRichCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.CatCoh GlobalTheory.AnPer GlobalTheory.AnPer.Charts TopologicalSpace
open GlobalTheory GlobalTheory.AnPer GlobalTheory.AnPer.Charts
variable {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ}
set_option autoImplicit false
open CategoryTheory TopologicalSpace
variable {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ]
  {F : _root_.GlobalTheory.AnPer.Fam I g Λ}

theorem GlobalTheory.AnPer.Charts.exists_primitive_of_rich {I : Type} [Fintype I] {g : ℕ} {Λ : Type}
    [AddCommGroup Λ] {F : _root_.GlobalTheory.AnPer.Fam I g Λ}
    (K : _root_.GlobalTheory.AnPer.Charts F) (hR : K.Rich)
    (hB : K.Based)
    (a : ∀ k k', K.le 0 k' k → _root_.GlobalTheory.AnPer.Hol (K.W k'))
    (ω : ∀ k, Fin g → _root_.GlobalTheory.AnPer.Hol (K.W k))
    (hcoc : ∀ k k' k'' (e : K.le 0 k' k)
      (e' : K.le 0 k'' k') (e'' : K.le 0 k'' k),
      a k k'' e'' = _root_.GlobalTheory.AnPer.Charts.sh e' (a k k' e) + a k' k'' e')
    (hcl : ∀ k i j, _root_.GlobalTheory.AnPer.dw i (ω k j) =
      _root_.GlobalTheory.AnPer.dw j (ω k i))
    (hd : ∀ k k' (e : K.le 0 k' k) i,
      ω k' i - _root_.GlobalTheory.AnPer.Charts.sh e (ω k i) =
        _root_.GlobalTheory.AnPer.dw i (a k k' e)) :
    ∃ G : ∀ k, _root_.GlobalTheory.AnPer.Hol (K.W k),
      (∀ k i, _root_.GlobalTheory.AnPer.dw i (G k) = ω k i) ∧
      ∀ k k' (e : K.le 0 k' k),
        a k k' e = G k' - _root_.GlobalTheory.AnPer.Charts.sh e (G k) := by sorry
