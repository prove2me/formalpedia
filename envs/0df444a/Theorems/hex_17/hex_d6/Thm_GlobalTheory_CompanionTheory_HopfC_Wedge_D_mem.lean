-- Prove2me | Theorems.hex_17.hex_d6.Thm_GlobalTheory_CompanionTheory_HopfC_Wedge_D_mem
-- name    : GlobalTheory.CompanionTheory.HopfC.Wedge.D_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:03:21.447974+00:00
-- url     : https://prove2.me/theorems/17d66bef-79d5-46c4-85d2-cc7d4e0958ee
-- title:
--   Wedge: D mem
-- statement:
--   The Wedge construction uses the D mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionLoweringDerivationFormula.lean#L124-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionLoweringDerivationFormula.lean#L124-L133

import Mathlib
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_f8.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionLoweringDerivationFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC GlobalTheory.CompanionTheory.HopfC.Wedge
variable {R : Type} [CommRing R] {H : ℕ → Type} [∀ n, AddCommGroup (H n)] [∀ n, Module R (H n)]
variable {L : ∀ n, H 1 →ₗ[R] H n →ₗ[R] H (n + 1)}
  {D : ∀ n, Module.Dual R (H 1) → H (n + 1) →ₗ[R] H n} {τ : ∀ n, H n →ₗ[R] H n}

theorem GlobalTheory.CompanionTheory.HopfC.Wedge.D_mem (hD : ∀ n l x z, D (n + 1) l (L (n + 1) x z) = l x • τ (n + 1) z - L n x (D n l z))
    {J : Type} (b : J → H 1) {T : Set J} {l : Module.Dual R (H 1)} (hl : ∀ j ∈ T, l (b j) = 0)
    (n : ℕ) {w : H (n + 1 + 1)} (hw : w ∈ M L b T (n + 1)) : D (n + 1) l w ∈ M L b T n := by sorry
