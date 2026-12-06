-- Prove2me | Theorems.hex_46.hex_ec.Thm_GlobalTheory_CompanionTheory_CrystallineChernClass_exu_core
-- name    : GlobalTheory.CompanionTheory.CrystallineChernClass.exu_core
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:54:33.383283+00:00
-- url     : https://prove2.me/theorems/46ec5607-e98e-5541-93f0-aece60088313
-- title:
--   Crystalline Chern Class: exu core
-- statement:
--   The Crystalline Chern Class construction uses the exu core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUniqueChernClassNilpotentBase.lean#L123-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUniqueChernClassNilpotentBase.lean#L123-L151

import Mathlib
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_3f.hex_92.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_DatPull
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_1b.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyRestrictionBetweenStableFamiliesStatement
import Definitions.hex_47.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechRefinementCohomologyBijectiveStatement
import Definitions.hex_1d.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCrystallineLift
import Definitions.hex_1f.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineCocycleClosedStatement
import Definitions.hex_0d.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueChernClassNilpotentBase
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb GroundTheory.PAdicHodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CrystallineChernClass
variable {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {b : Base} {ht : b.t = 1}
  {κ : O →+* b.R ⧸ b.I}

theorem GlobalTheory.CompanionTheory.CrystallineChernClass.exu_core (D : E.LineData X) (Q : ObjectProperty (Thick ((B.schFn q).cr b ht κ)))
    (hQ : ∀ T, Q T ↔ ∃ a : Spec (CommRingCat.of (T.B ⧸ T.J)) ⟶ D.Y, a ≫ D.f = B.thPt T)
    {Λ : Type} [CommRing Λ] (c : Λ →+* b.R) (N : ℕ)
    (hbij : Function.Bijective ((CH.Mor.restrict (B.OM ((B.schFn q).cr b ht κ) c) Q.ι).pull 2))
    (hN : ∀ (T : Thick ((B.schFn q).cr b ht κ)) (k : ℕ), N ≤ k → (k.factorial : T.B) = 0) :
    ∃! x, B.IsFirstChernClassOfLineBundle (q := q) (b := b) (ht := ht) (κ := κ) D c N x := by sorry
