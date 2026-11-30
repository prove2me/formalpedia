-- Prove2me | Theorems.hex_16.hex_df.Thm_Formalism_MainNotions_J_mu_frac
-- name    : Formalism.MainNotions.J.mu_frac
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:09:27.302529+00:00
-- url     : https://prove2.me/theorems/16dfdfb1-b3bd-5da6-b2bf-be18659f55ce
-- title:
--   J: mu frac
-- statement:
--   The J construction uses the mu frac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L73-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L73-L170

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Pointwise
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.HN
variable {K V ι : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
  [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Fintype ι] [DecidableEq ι]

theorem Formalism.MainNotions.J.mu_frac (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
    (hX : ∀ v, IsUnit (X v).det) (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (hI : I ≠ 0)
    (M N : Submodule (𝓞 K) V)
    (hN : N = Submodule.span (𝓞 K) {x | ∃ a ∈ I, ∃ y ∈ M, x = (a : K) • y})
    (hfg : N.FG) (hN0 : N ≠ ⊥) :
    muDef b X N = muDef b X M -
      2 * Real.log ((FractionalIdeal.absNorm I : ℚ) : ℝ) / (finrank ℚ K : ℝ) := by sorry
