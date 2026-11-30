-- Prove2me | Theorems.hex_3e.hex_32.Thm_CrystallineSemistableComparison_Auxff_term_cupC
-- name    : CrystallineSemistableComparison.Auxff.term_cupC
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:26:14.685495+00:00
-- url     : https://prove2.me/theorems/3e326faa-aba5-5c95-8c69-bb404e5869e8
-- title:
--   Auxff: term cup C
-- statement:
--   The Auxff construction uses the term cup C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/TotPairing.lean#L233-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/TotPairing.lean#L233-L240

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_f8.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TotalComplexPairingSign
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxff
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.CH

theorem CrystallineSemistableComparison.Auxff.term_cupC {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {F₁ : C ⥤ ModuleCat.{w} R}
    {F₂ : C ⥤ ModuleCat.{w'} R} {F₃ : C ⥤ ModuleCat.{w''} R} (P : Pairing F₁ F₂ F₃) {p q a m : ℕ} (h : p + q = a)
    (s : ComposableArrows C m) (f : Cn F₁ p) (g : Cn F₂ q) (k : Fin (a + 1) → Fin (m + 1)) (hk : Monotone k) :
    term F₃ s (P.cupC h f g) k hk = P.μ _ (term F₁ s f (k ∘ front h) (hk.comp (front_mono h)))
      (term F₂ s g (k ∘ back h) (hk.comp (back_mono h))) := by sorry
