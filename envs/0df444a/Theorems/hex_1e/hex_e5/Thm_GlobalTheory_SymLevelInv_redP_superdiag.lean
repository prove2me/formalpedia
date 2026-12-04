-- Prove2me | Theorems.hex_1e.hex_e5.Thm_GlobalTheory_SymLevelInv_redP_superdiag
-- name    : GlobalTheory.SymLevelInv.redP_superdiag
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:48:41.722319+00:00
-- url     : https://prove2.me/theorems/1ee5fc17-66d5-52dc-ba24-1fb23e542cb4
-- title:
--   Sym Level Inv: red P superdiag
-- statement:
--   The Sym Level Inv construction uses the red P superdiag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharSymMulInvEqOne.lean#L283-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharSymMulInvEqOne.lean#L283-L305

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.SymLevelInv
open Loc LocE
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
variable {P q}

theorem GlobalTheory.SymLevelInv.redP_superdiag {k₀ rS r t n : ℕ} (hr : k₀ + rS < r) (hn : r ≤ n)
    {g : Sp E (n + 0) ≃ₗ[E] Sp E (n + 0)} (hg : g ∈ JGsym P q k₀ rS r t n 0) (ex : ℕ → ℕ) :
    redP P (∑ i ∈ Finset.range (k₀ - 1), entB q k₀ 0 n 0 n ex ex g.toLinearMap i (i + 1) +
      ∑ i ∈ Finset.range (r - k₀ - 1), entB q k₀ 0 n 0 n ex ex g.toLinearMap (k₀ + i) (k₀ + i + 1)) =
    ∑ i ∈ Finset.range (k₀ - 1), redP P (mat g i (i + 1)) +
      ∑ i ∈ Finset.range (r - k₀ - 1), redP P (mat g (k₀ + i) (k₀ + i + 1)) := by sorry
