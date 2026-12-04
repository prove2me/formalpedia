-- Prove2me | Theorems.hex_3e.hex_5d.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_form_rep
-- name    : GlobalTheory.CompanionTheory.OntoFirstChernCocycle.form_rep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:20:51.532305+00:00
-- url     : https://prove2.me/theorems/3e5d48cd-fefa-55fe-92b1-4d48a149f9a8
-- title:
--   Onto First Chern Cocycle: form rep
-- statement:
--   The Onto First Chern Cocycle construction uses the form rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PderivComp1PtZeroEqZero.lean#L193-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PderivComp1PtZeroEqZero.lean#L193-L230

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_b3.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdeal
import Definitions.hex_e9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConeLift
import Definitions.hex_38.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PderivComp1PtZeroEqZero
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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoFirstChernCocycle
universe v u
variable {R : Type} [CommRing R] {E : Type u} [Category.{v} E] {H : E ⥤ CommAlgCat.{0} R} (a b : IdF H)

theorem GlobalTheory.CompanionTheory.OntoFirstChernCocycle.form_rep (hab : ∀ T x y, x ∈ a.S T → y ∈ a.S T → x * y ∈ b.S T) (W W' : ∀ {c c' : E}, (c ⟶ c') → (H.obj c')ˣ)
    (hW : ∀ {c c' : E} (φ : c ⟶ c'), ((W φ : (H.obj c')ˣ) : H.obj c') - 1 ∈ a.S c')
    (hW' : ∀ {c c' : E} (φ : c ⟶ c'), ((W' φ : (H.obj c')ˣ) : H.obj c') - 1 ∈ a.S c')
    (τ : ∀ c, (H.obj c)ˣ) (hτ : ∀ {c c' : E} (φ : c ⟶ c'), W φ = W' φ * (τ c' * (mu φ (τ c))⁻¹))
    (u g : ∀ c, H.obj c) (h1 : ∀ c, (τ c : H.obj c) * u c - 1 ∈ a.S c) (h2 : ∀ c, g c + τ c ∈ a.S c)
    (hx : CH.d (sq a b) 1 (dl a b W hW - dl a b W' hW') = 0) :
    Rep a b (fun s : ComposableArrows E 1 => g (s.obj (Fin.last 1)) * (u (s.obj (Fin.last 1)) - mv s (u (s.obj 0))))
      ((CH.cx (sq a b)).cls _ hx) := by sorry
