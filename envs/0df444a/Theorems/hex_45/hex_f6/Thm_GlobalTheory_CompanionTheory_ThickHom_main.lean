-- Prove2me | Theorems.hex_45.hex_f6.Thm_GlobalTheory_CompanionTheory_ThickHom_main
-- name    : GlobalTheory.CompanionTheory.ThickHom.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:01:04.425262+00:00
-- url     : https://prove2.me/theorems/45f6aa8f-556a-5bc6-9132-4a6da1acb99d
-- title:
--   Thick Hom: main
-- statement:
--   The Thick Hom construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsLiftToThickening.lean#L93-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsLiftToThickening.lean#L93-L119

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_08.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftHomExistsUnique
import Definitions.hex_a8.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleLiftingOfNilIdeal
import Definitions.hex_5d.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtendedDividedPowers
import Definitions.hex_55.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLiftToThickening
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
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThickHom
variable {O : Type} [CommRing O] {F : Fn O} {d : ℕ} (s : F.Small d) {b : Base} (ht : b.t = 1)
  {κ : O →+* b.R ⧸ b.I}
variable (𝓛 : Lift s.a (fun k => (s.T k : s.R)) b.R b.I κ) (δ : DividedPowers (b.I.map 𝓛.i))
  (hδ : IsDPMorphism b.γ δ 𝓛.i) (hp : b.p ≠ 0) (hn : IsNilpotent (b.p : b.R))

theorem GlobalTheory.CompanionTheory.ThickHom.main (T : Thick (F.cr b ht κ)) :
    ∃ g : s.R →+* T.B ⧸ T.J,
      (∀ (c : liftObj s ht 𝓛 δ hδ hp hn ⟶ T) (r : s.R) (z : 𝓛.D),
        Ideal.Quotient.mk _ z = 𝓛.j r → Ideal.Quotient.mk T.J (c.φ z) = g r) ∧
      F.Pt.map (CommRingCat.ofHom g) s.y₀ = T.y.1.2 ∧
      ∀ u : Fin d → T.B, (∀ k, Ideal.Quotient.mk T.J (u k) = g (s.T k)) →
        ∃! c : liftObj s ht 𝓛 δ hδ hp hn ⟶ T, ∀ k, c.φ (𝓛.t k) = u k := by sorry
