-- Prove2me | Theorems.hex_33.hex_d1.Thm_GlobalTheory_CompanionTheory_ContractingCosets_le_of_eq_central_mul
-- name    : GlobalTheory.CompanionTheory.ContractingCosets.le_of_eq_central_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:32:52.072412+00:00
-- url     : https://prove2.me/theorems/33d1327c-3e34-5113-a8ff-04dcad782d0d
-- title:
--   Contracting Cosets: le of eq central mul
-- statement:
--   The Contracting Cosets construction uses the le of eq central mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractingDoubleCosetMeasurable.lean#L62-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractingDoubleCosetMeasurable.lean#L62-L138

import Mathlib
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_61.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideSide
import Definitions.hex_68.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractingDoubleCosetMeasurable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContractingCosets
open ValuativeRel Matrix GroundTheory.Automorphic.GLnLocal
variable {k : Type} [Field k] [ValuativeRel k]

theorem GlobalTheory.CompanionTheory.ContractingCosets.le_of_eq_central_mul {N : ℕ} [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {δ : Fin N → k} (t : kˣ) (ht : valuation k (t : k) < 1)
    (hδ : ∀ i, δ i = t ∨ δ i = 1) {i₁ i₂ : Fin N} (h₁ : δ i₁ = t) (h₂ : δ i₂ = 1)
    {a : GL (Fin N) k} (ha : (a : Matrix (Fin N) (Fin N) k) = diagonal δ)
    {p q z : GL (Fin N) k} (hp : p ∈ integralGL k N) (hq : q ∈ integralGL k N)
    (hz : z ∈ Subgroup.center (GL (Fin N) k)) {r r' : ℕ}
    (h : a ^ r = z * (p * a ^ r' * q)) : r ≤ r' := by sorry
