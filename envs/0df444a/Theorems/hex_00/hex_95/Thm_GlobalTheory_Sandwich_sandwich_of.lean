-- Prove2me | Theorems.hex_00.hex_95.Thm_GlobalTheory_Sandwich_sandwich_of
-- name    : GlobalTheory.Sandwich.sandwich_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:19:07.699838+00:00
-- url     : https://prove2.me/theorems/00953836-05ab-5ee9-af2d-f033da6b406d
-- title:
--   Sandwich: sandwich of
-- statement:
--   The Sandwich construction uses the sandwich of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachLatticeSandwichAinf.lean#L168-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachLatticeSandwichAinf.lean#L168-L243

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_13.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityTensorAinfCoefficientsStatement
import Definitions.hex_d9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeSandwichAinf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.Sandwich
variable (S : Sit) (E : S.Comparison₂)

theorem GlobalTheory.Sandwich.sandwich_of
    (hA : ∀ (p q : Type) [Fintype p] [Fintype q] (Z : Matrix p q S.RW) (P : Matrix p p S.RA)
      (P' : Matrix q q S.RA) (Y : Matrix p q S.RA),
      Z.map S.φR = P.map S.inclR * Z * P'.map S.inclR + Y.map S.inclR →
        ∀ a b, Z a b ∈ Set.range S.inclR)
    (hx : S.φR (S.inclR (E.io S.W.X)) = S.inclR (E.io S.W.X) * S.inclR (E.io S.W.Q))
    [Nontrivial S.O]
    (T : LocLat S.G S.Qp S.LL S.O) (M0 h0 : ℕ) (N : Submodule (LetA S.O S.n) (S.W.DD T))
    (hW : WClauses S E T M0 h0 N) :
    (∀ y ∈ N, (S.inclR (E.io S.W.X)) ^ M0 • E.jD T y ∈ LinearMap.range (TWincl S.inclR T)) ∧
    ∀ t : ↥T.L.T, (S.inclR (E.io S.W.X)) ^ h0 • ((1 : S.RW) ⊗ₜ[S.O] t) ∈
      Submodule.span S.O {z : TW S.RW T | ∃ (a : S.RA), ∃ y ∈ N, z = S.inclR a • E.jD T y} := by sorry
