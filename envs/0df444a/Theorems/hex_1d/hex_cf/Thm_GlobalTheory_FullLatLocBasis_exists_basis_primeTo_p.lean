-- Prove2me | Theorems.hex_1d.hex_cf.Thm_GlobalTheory_FullLatLocBasis_exists_basis_primeTo_p
-- name    : GlobalTheory.FullLatLocBasis.exists_basis_primeTo_p
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:34:33.383404+00:00
-- url     : https://prove2.me/theorems/1dcff6e5-9ade-5030-9dd2-476b5856e7e0
-- title:
--   Full Lat Loc Basis: exists basis prime To p
-- statement:
--   The Full Lat Loc Basis construction uses the exists basis prime To p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullLatticePrimeToPBasis.lean#L8-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullLatticePrimeToPBasis.lean#L8-L53

import Mathlib
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
import Definitions.hex_4c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissibleLatticeBasisExists
import Definitions.hex_6d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullLatticePrimeToPBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt GlobalTheory.LieRead
open GlobalTheory GlobalTheory.FullLatLocBasis

theorem GlobalTheory.FullLatLocBasis.exists_basis_primeTo_p : ∀ (K : Type) [Field K] [NumberField K] (g p : ℕ) [Fact p.Prime]
    (L : Submodule (𝓞 K) (Fin g → K)), Full L → ∃ (x : Fin g → Fin g → K) (s : ℕ), (∀ i, x i ∈ L) ∧
      LinearIndependent K x ∧ ¬ p ∣ s ∧ ∀ v ∈ L, (s : K) • v ∈ Submodule.span (𝓞 K) (Set.range x) := by sorry
