-- Prove2me | Theorems.hex_0b.hex_08.Thm_GlobalTheory_CompanionTheory_EisSec_ent
-- name    : GlobalTheory.CompanionTheory.EisSec.ent
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:15:58.070628+00:00
-- url     : https://prove2.me/theorems/0b088de3-65d2-58fc-ba02-777ce6db31eb
-- title:
--   Eis Sec: ent
-- statement:
--   The Eis Sec construction uses the ent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TriangularLowerRightDiag.lean#L147-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TriangularLowerRightDiag.lean#L147-L170

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_57.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TriangularLowerRightDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisSec
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
variable {F E R : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [CommRing R]
  {ι : Type} [Fintype ι] [DecidableEq ι] {A : Ad E R} {ε : ℤˣ}

theorem GlobalTheory.CompanionTheory.EisSec.ent {i : ι} (hi : ∀ x, x = i) (p : A.uQ ε (Set.univ : Set ι)) :
    pm p (.inr i) (.inl i) = 0 ∧ qm p (.inr i) (.inl i) = 0 ∧
    pm p (.inl i) (.inl i) * qm p (.inl i) (.inl i) = 1 ∧ pm p (.inr i) (.inr i) * qm p (.inr i) (.inr i) = 1 ∧
    pm p (.inl i) (.inl i) * A.σ (pm p (.inr i) (.inr i)) = 1 ∧
    ((ε : ℤ) : R) * pm p (.inr i) (.inr i) * A.σ (pm p (.inl i) (.inr i)) +
      pm p (.inl i) (.inr i) * A.σ (pm p (.inr i) (.inr i)) = 0 := by sorry
