-- Prove2me | Theorems.hex_2d.hex_93.Thm_GlobalTheory_CompanionTheory_RootsLC_exists_idempotents_of_root_of_unity
-- name    : GlobalTheory.CompanionTheory.RootsLC.exists_idempotents_of_root_of_unity
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:06:02.006966+00:00
-- url     : https://prove2.me/theorems/2d938517-3ef0-5d8b-b430-4e76d24bd31f
-- title:
--   Roots LC: exists idempotents of root of unity
-- statement:
--   The Roots LC construction uses the exists idempotents of root of unity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentsOfPrimePowerRootOfUnity.lean#L199-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentsOfPrimePowerRootOfUnity.lean#L199-L254

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_2c.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralLocalizationAwayInRing
import Definitions.hex_ac.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectoidXiNonZeroDivisor
import Definitions.hex_a4.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueIdempotentLiftTiltStatement
import Definitions.hex_9c.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsOfPrimePowerRootOfUnity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RootsLC

theorem GlobalTheory.CompanionTheory.RootsLC.exists_idempotents_of_root_of_unity {l : ℕ} [Fact l.Prime] (A : PAlg l)
    (hV : R.Val (l : A.U)) (n : ℕ) (ζ : OC l) (hζ : IsPrimitiveRoot ζ (l ^ n)) (z : A.U)
    (hz : z ^ l ^ n = 1) :
    ∃ e : ZMod (l ^ n) → A.A,
      (haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩;
        CompleteOrthogonalIdempotents e) ∧
      ∀ c, A.sharp (e c) * (z - A.oC ζ ^ c.val) = 0 := by sorry
