-- Prove2me | Theorems.hex_1a.hex_4b.Thm_GlobalTheory_CompanionTheory_CupRep_term_fc
-- name    : GlobalTheory.CompanionTheory.CupRep.term_fc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:35:03.413068+00:00
-- url     : https://prove2.me/theorems/1a4b49b3-c17f-5df0-9af2-d09a8b192304
-- title:
--   Cup Rep: term fc
-- statement:
--   The Cup Rep construction uses the term fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CupListRepresentativeOfForms.lean#L84-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CupListRepresentativeOfForms.lean#L84-L102

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CupRep
open GlobalTheory.CompanionTheory.CocProd
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {Fil : ℤ → IdF Φ.A} {d : ℕ}
  (E : Frame Φ d) (σ : ∀ T : C, E.D ⟶ T)

theorem GlobalTheory.CompanionTheory.CupRep.term_fc {j n : ℕ} (I : Fin j → Fin d) (x : Φ.A.obj E.D) (s : ComposableArrows C n)
    (g : Fin (j + 1) → Fin (n + 1)) (hg : Monotone g) :
    (show Φ.A.obj (s.obj (Fin.last n)) from CH.term (CH.modF Φ.A) s (fc E σ I x) g hg) =
      (∏ k : Fin j, ga E σ (I k) s (g k.castSucc) (g k.succ) (hg (Fin.castSucc_lt_succ (i := k)).le)) *
      (Φ.A.map (s.map (homOfLE (Fin.le_last (g (Fin.last j)))))).hom ((Φ.A.map (σ _)).hom x) := by sorry
