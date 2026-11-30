-- Prove2me | Theorems.hex_28.hex_57.Thm_GlobalTheory_SmallRankMass_transference_rat
-- name    : GlobalTheory.SmallRankMass.transference_rat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:00:20.927205+00:00
-- url     : https://prove2.me/theorems/2857f22c-a75b-554a-a0a1-c0cc9784378a
-- title:
--   Small Rank Mass: transference rat
-- statement:
--   The Small Rank Mass construction uses the transference rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsBoundedBasis.lean#L51-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsBoundedBasis.lean#L51-L104

import Mathlib
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_02.hex_3c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_MassTelescope
import Definitions.hex_7d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMassUpperBound
import Definitions.hex_4f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPositiveAdd
import Definitions.hex_64.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBoundedBasis
import Theorems.hex_df.hex_9c.Thm_GlobalTheory_ShortVectors_transference_rat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Submodule
open ReciprocityTheory.ChartRestriction.G.FD (herm cc fdeg rdE)
open Formalism.MainNotions.StandardLattice (stdForm stdLat)
open Formalism.HermitianLatticesTheory (gmap isom genus)
open GlobalTheory GlobalTheory.SmallRankMass

theorem GlobalTheory.SmallRankMass.transference_rat {V : Type} [AddCommGroup V] [Module ℚ V] {M : ℕ} (hM : 1 ≤ M) (b : Basis (Fin M) ℚ V)
    (B : LinearMap.BilinForm ℚ V) (hs : B.IsSymm) (hp : ∀ x, 0 ≤ B x x) (hn : B.Nondegenerate)
    (lam : ℝ) (hlam : 0 < lam)
    (hmin : ∀ u, u ≠ 0 → (∀ j, ∃ k : ℤ, B u (b j) = k) → lam ^ 2 ≤ (B u u : ℝ)) :
    ∃ v : Fin M → V, (∀ i, v i ∈ span ℤ (Set.range b)) ∧ LinearIndependent ℚ v ∧
      ∀ i, (B (v i) (v i) : ℝ) ≤ (5 / 4 * ((M : ℝ) / lam)) ^ 2 := by sorry
