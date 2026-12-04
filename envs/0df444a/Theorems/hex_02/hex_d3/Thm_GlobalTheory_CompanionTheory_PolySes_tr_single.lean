-- Prove2me | Theorems.hex_02.hex_d3.Thm_GlobalTheory_CompanionTheory_PolySes_tr_single
-- name    : GlobalTheory.CompanionTheory.PolySes.tr_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:56:11.282124+00:00
-- url     : https://prove2.me/theorems/02d3dad1-d542-5881-bca4-37a53b464f32
-- title:
--   Poly Ses: tr single
-- statement:
--   The Poly Ses construction uses the tr single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationCriticalComparisonMap.lean#L55-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationCriticalComparisonMap.lean#L55-L58

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_6d.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMap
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
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PolySes
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}

theorem GlobalTheory.CompanionTheory.PolySes.tr_single {T T' : C} (φ : T ⟶ T') (t : Φ.A.obj T') (n : ℕ) (y : Φ.A.obj T) :
    tr φ t (Finsupp.single n y) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, Finsupp.single p.1 ((Φ.A.map φ).hom y * Φ.dp p.2 t) := by sorry
