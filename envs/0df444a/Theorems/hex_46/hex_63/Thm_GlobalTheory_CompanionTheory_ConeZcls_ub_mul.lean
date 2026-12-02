-- Prove2me | Theorems.hex_46.hex_63.Thm_GlobalTheory_CompanionTheory_ConeZcls_ub_mul
-- name    : GlobalTheory.CompanionTheory.ConeZcls.ub_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:40:44.381054+00:00
-- url     : https://prove2.me/theorems/4663dbe9-ecb7-5735-bd2b-d44aa384ca3e
-- title:
--   Cone Zcls: ub mul
-- statement:
--   The Cone Zcls construction uses the ub mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeCocycleClassIndependent.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeCocycleClassIndependent.lean#L21-L24

import Mathlib
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_6e.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedLogMultiplicative
import Definitions.hex_b3.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdeal
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeZcls
variable {X : Scheme.{0}} {D : E.LineData X}

theorem GlobalTheory.CompanionTheory.ConeZcls.ub_mul {A : Type} [CommRing A] (a b c : Spec (CommRingCat.of A) ⟶ D.Y) (h : a ≫ D.f = b ≫ D.f)
    (h' : b ≫ D.f = c ≫ D.f) : ub a b h * ub b c h' = ub a c (h.trans h') := by sorry
