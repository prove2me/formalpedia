-- Prove2me | Theorems.hex_47.hex_2a.Thm_CrystallineSemistableComparison_Onto_FormCupProduct_term_eq
-- name    : CrystallineSemistableComparison.Onto.FormCupProduct.term_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T11:16:23.375087+00:00
-- url     : https://prove2.me/theorems/472a1248-d5a0-513d-acd9-cde3ef343e89
-- title:
--   Form Cup Product: term eq
-- statement:
--   The Form Cup Product construction uses the term eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/FormCup.lean#L130-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/FormCup.lean#L130-L143

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_a9.hex_39.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_FormCup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.FormCupProduct
open CrystallineSemistableComparison.Onto Pb HT
variable {K : Type} [Field K] {Z : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {V : Z.Opens}

theorem CrystallineSemistableComparison.Onto.FormCupProduct.term_eq (Λ : Lifts q V) {a n : ℕ}
    (f : CH.Cn (Pb.sq ((thFil (smFun Z q) (a : ℤ)).res (inU q V).ι) ((thFil (smFun Z q) ((a : ℤ) + 1)).res (inU q V).ι)) a) (x₀ : Sec q V) (x : Fin a → Sec q V)
    (hf : ∀ s, (show sqM ((thFil (smFun Z q) (a : ℤ)).res (inU q V).ι)
      ((thFil (smFun Z q) ((a : ℤ) + 1)).res (inU q V).ι) _ from f s).1 = Ideal.Quotient.mk _ (Λ.form x₀ x s))
    (s : ComposableArrows (inU q V).FullSubcategory n) (e : Fin (a + 1) → Fin (n + 1)) (he : Monotone e) :
    CH.term _ s f e he = sqMk (thFil (smFun Z q) (a : ℤ)) (thFil (smFun Z q) ((a : ℤ) + 1))
      ((s.map (homOfLE (Fin.le_last (e (Fin.last a))))).hom.φ (Λ.form x₀ x (he.functor ⋙ s)))
      ((thFil (smFun Z q) (a : ℤ)).map_mem (s.map (homOfLE (Fin.le_last (e (Fin.last a))))).hom
        (form_mem Λ (he.functor ⋙ s) x₀ x)) := by sorry
