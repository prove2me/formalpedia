-- Prove2me | Theorems.hex_3c.hex_97.Thm_Formalism_MainNotions_LatticeVariant_run_packs
-- name    : Formalism.MainNotions.LatticeVariant.run_packs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:05:57.611899+00:00
-- url     : https://prove2.me/theorems/3c97be55-8ba6-52b5-9d83-c6755e1455f6
-- title:
--   Lattice Variant: run packs
-- statement:
--   The Lattice Variant construction uses the run packs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L2039-L2099
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L2039-L2099

import Mathlib
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_38.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWHeckeDetFactors
import Definitions.hex_c8.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleySignature
import Definitions.hex_49.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvectorBis
import Definitions.hex_1a.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfMonicRoot
import Definitions.hex_8c.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_LinearIndependentSmulOfNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeVariant
open Formalism.IrreducibleCountingLemmas.TW
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism.MainNotions.IntegralHeckeForms (HkIdx hkO TwOK T3 IsLatIn sIdx specU)
open Formalism.MainNotions.BlochKatoReduction.Gen (psiAt nval SetHyp PsiOk partA partAT partC partD)
open scoped TensorProduct
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} {Y : NExp D.R D.host D.what₂ D.LL0 N X}
open Classical

theorem Formalism.MainNotions.LatticeVariant.run_packs (bkP : Formalism.MainNotions.BlochKatoReduction.Gen.BKPh X) (N0 : X.Tw → ℕ) (h2 : SelmerSeriesChoice Y bkP N0) (i : X.Tw) (hi : X.NonzeroIndexPlace i)
    (hS : SetHyp bkP i) (eps' : ℝ) (he : 0 < eps') (A0 : Finset (PlE D.host))
    (pk : ∀ x : JB D, Pack Y i x.1.1 x.2) (hmain : ∀ x, (pk x).Main) :
    ∃ (Q : Finset (PlE D.host)) (k' : ℕ) (ψ' : X.RCG i Q →* (X.Ok i k')ˣ) (M : ℕ)
      (χ : Multiplicative (DelQM D.host (X.l i) Q M) →* (X.Ok i k')ˣ),
      PsiOk i A0 Q k' ψ' ∧ (∀ x, ∀ a ∈ (pk x).S, Disjoint Q (Y.lev i x.1.1 x.2 a)) ∧
      ψ'.comp (X.art i Q) = χ.comp (Y.delU i Q M) ∧
      partA bkP i Q k' ψ' eps' ∧ partAT bkP i Q k' ψ' eps' ∧
      partC N0 i Q k' ψ' eps' ∧ partD i Q k' ψ' eps' ∧
      ∃ epsB : ℕ → Bool → ℝ, (∀ j b, 0 ≤ epsB j b) ∧
        ∑ j ∈ Finset.Icc 1 D.R.m, ∑ b : Bool, epsB j b ≤ eps' ∧
        ∀ x : JB D, IsLatIn ((pk x).Yl Q M k' (psiAt x.2 χ)) ((pk x).VKk k') ∧
          sIdx (X.l i) ((pk x).B.baseChange (X.Ok i k')) ((pk x).Yl Q M k' (psiAt x.2 χ)) ≤
            sIdx (X.l i) (pk x).B (pk x).Th + epsB x.1.1 x.2 := by sorry
