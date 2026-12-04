-- Prove2me | Theorems.hex_3b.hex_77.Thm_GlobalTheory_FunObj_exists_isSqOf
-- name    : GlobalTheory.FunObj.exists_isSqOf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:35:01.395489+00:00
-- url     : https://prove2.me/theorems/3b770567-4bbb-50dc-9634-7b830afb4916
-- title:
--   Fun Obj: exists is Sq Of
-- statement:
--   The Fun Obj construction uses the exists is Sq Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/FinitePrimesUnder.lean#L375-L402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/FinitePrimesUnder.lean#L375-L402

import Mathlib
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
import Definitions.hex_53.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_VpBounds
import Definitions.hex_7e.hex_67.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_LeafHypothesesConst
import Definitions.hex_6c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOfBalanced
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOne
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField Polynomial
open scoped Pointwise nonZeroDivisors
open Formalism.DivisionValues (vw)
open Formalism.PairingDivisionLocalBalance (wt)
open Formalism.L2.Host (HChar embTau)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples
open GlobalTheory GlobalTheory.FunObj
open SqNum
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
open Classical

theorem GlobalTheory.FunObj.exists_isSqOf {W : G.Weil} {B : Frames G} {ρ : RealMatch W} {C : ℝ} {μ₀ : T} {μ : Formalism.PairingDivisionLocalBalance.Pl D.what₂.LL → T}
    {rq : T → Fin D.R.m × Fin D.R.m → D.what₂.LL} {zA zA' : Fin D.R.m × Fin D.R.m → D.what₂.LL} {dl}
    (h1 : ∀ ij : Fin D.R.m × Fin D.R.m, ∃ c : T → ℂ, c μ₀ ≠ 0 ∧ ∀ t, (t = μ₀ ∨ ∃ w, μ w = t) →
      SquareNonzero W B ρ t ij.1 ij.2 ∧ IsSquareConst W B ρ t ij.1 ij.2 (c t) ∧ D.what₂.embLL (rq t ij) * c μ₀ = c t)
    (h2 : ∃ δ t0 : ℂ, ∀ ij : Fin D.R.m × Fin D.R.m, ∃ P P' : GlobalTheory.NormSum.Pair D ⊤ δ t0 (levQ G.pl),
      IsBottom G μ₀ ij.1 ij.2 (condE G.pl) P P' ∧ D.what₂.embLL (zA ij) = (P.norm : ℂ) ∧
        D.what₂.embLL (zA' ij) = (P'.norm : ℂ))
    (h3 : ∀ (ij : Fin D.R.m × Fin D.R.m) (s : ℕ), 1 ≤ s → s ≤ halfRank D ij.1 ij.2 → ∃ zd g n,
      IsTorVal G μ₀ ij.1 ij.2 s zd g ∧ IsDenom G ij.1 ij.2 s n ∧ {l | l.Prime ∧ n l ≠ 0}.Finite)
    (h4 : IsIntExp G C dl) (h5 : {w | μ w ≠ μ₀}.Finite) :
    ∃ zT zTd gT ch N0 Sd Se Bw, IsSqOf W B ρ C μ₀ μ rq zA zA' zT zTd gT ch N0 Sd Se dl Bw := by sorry
