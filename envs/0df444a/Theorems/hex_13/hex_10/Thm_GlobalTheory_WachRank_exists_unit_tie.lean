-- Prove2me | Theorems.hex_13.hex_10.Thm_GlobalTheory_WachRank_exists_unit_tie
-- name    : GlobalTheory.WachRank.exists_unit_tie
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:47:39.369249+00:00
-- url     : https://prove2.me/theorems/13103749-2768-534c-b994-f7d430ea8f9a
-- title:
--   Wach Rank: exists unit tie
-- statement:
--   The Wach Rank construction uses the exists unit tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankReducedLetterMatrixEqRankModMaximal.lean#L221-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankReducedLetterMatrixEqRankModMaximal.lean#L221-L242

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_4a.hex_9e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HeckeLFunctionIdealEulerProduct
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_4a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankReducedLetterMatrixEqRankModMaximal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WachRank
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {f : ℕ}
    {W : LocWach PD LL O v f} {RA' RW' : Type} [CommRing RA'] [CommRing RW'] [Algebra O RA'] [Algebra O RW']
    {inclR' : RA' →ₐ[O] RW'} {φR : RW' →ₐ[O] RW'} {gR : G → (RW' →ₐ[O] RW')} {πA : RA'}
    (E : EtTie W RA' RW' inclR' φR gR πA)

theorem GlobalTheory.WachRank.exists_unit_tie (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) {n : ℕ}
    (b : Module.Basis (Fin n) (LetA O f) ↥(W.N T)) (e : Module.Basis (Fin n) O ↥T.L.T) :
    ∃ M : Mx RW' n n, IsUnit M.det ∧
      ∀ k, E.jD T (b k : W.DD T) = ∑ j, M j k • Algebra.TensorProduct.basis RW' e j := by sorry
