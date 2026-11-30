-- Prove2me | Theorems.hex_03.hex_f4.Thm_CrystallineSemistableComparison_Auxfb_stair
-- name    : CrystallineSemistableComparison.Auxfb.stair
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:39:51.799232+00:00
-- url     : https://prove2.me/theorems/03f47787-36d0-595a-ba37-7775bd3012eb
-- title:
--   Auxfb: stair
-- statement:
--   The Auxfb construction uses the stair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/DcColSurj.lean#L31-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/DcColSurj.lean#L31-L82

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_77.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TotalComplexFlipIsomorphismStatement
import Definitions.hex_81.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatTransUpToSqPullbackStatement
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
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
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxfb
variable {R : Type} [CommRing R]

theorem CrystallineSemistableComparison.Auxfb.stair (K : DCx.{w} R) (s : R) (N : ℕ)
    (hex : ∀ p q, p + q + 1 = N → ExactUpTo s (K.dv p q) (K.dv p (q + 1)))
    (x : ∀ p q, K.X p q) (hx : x ∈ K.T N) (hD : ∀ p q, K.D x p (q + 1) = 0) :
    ∀ k, k ≤ N → ∃ y : ∀ p q, K.X p q, (∀ p q, p + q + 1 ≠ N → y p q = 0) ∧
      ∀ p q, N - k < q → (s ^ k • x - K.D y) p q = 0 := by sorry
