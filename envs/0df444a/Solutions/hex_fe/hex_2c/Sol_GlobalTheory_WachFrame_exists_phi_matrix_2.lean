-- Prove2me | solution 2 for GlobalTheory.WachFrame.exists_phi_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:31:27.061199+00:00
-- url     : https://prove2.me/submissions/ff0d5677-92df-447b-8584-8ed003f8936e

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_3c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WachRingFactsUnramifiedLevelOneStatement
import Definitions.hex_f3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemXSmulOfProjective
import Definitions.hex_ed.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisAddPiSmul
import Definitions.hex_fc.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpsOverLettersOfCrysWith
import Definitions.hex_e8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapLocRing
import Definitions.hex_3d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeHeightsFromHodgeJumps
import Definitions.hex_9b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalComparisonHolds
import Definitions.hex_08.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeightsFromJumpsIff
import Definitions.hex_b0.hex_2f.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HeightDescentMinors
import Definitions.hex_4a.hex_9e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HeckeLFunctionIdealEulerProduct
import Definitions.hex_66.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantWachModuleBasisOfNonnegJumps
import Theorems.hex_ee.hex_42.Thm_GlobalTheory_WachFrame_coe_eq_sum
import Theorems.hex_f8.hex_7d.Thm_GlobalTheory_WachFrame_exists_inc
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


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
open GlobalTheory GlobalTheory.WachFrame
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {f : ℕ}
    (W : LocWach PD LL O v f) {T : LocLat G Qp LL O} {n : ℕ}
variable (l : ℕ) [Fact l.Prime] [Algebra ℤ_[l] O]
namespace GlobalTheory.WachFrame
theorem _root_.solution (hI : ∀ a : O⟦X⟧, (∀ δ ∈ W.DelF, W.γ₀ δ a = a) → ∃ y, inc l O y = a)
    (b : Module.Basis (Fin n) (LetA O f) ↥(W.N T)) (hb : ∀ k, (b k : W.DD T) ∈ W.NΔ T)
    (hφ : ∀ x ∈ W.N T, W.φD T x ∈ W.N T) :
    ∃ Pm : ZMod f → Matrix (Fin n) (Fin n) O⟦X⟧, ∀ k, W.φD T (b k : W.DD T) =
      ∑ m, (fun i => inc l O (Pm i m k) : LetA O f) • (b m : W.DD T) := by
  have h : ∀ i m k, ∃ z, inc l O z = b.repr ⟨W.φD T (b k : W.DD T), hφ _ (b k).2⟩ m i := fun i m k =>
    exists_inc W l hI b hb _ (fun δ hδ => by
      change W.γD T δ (W.φD T (b k : W.DD T)) = W.φD T (b k : W.DD T)
      rw [← W.φγ_comm, (hb k).2 δ hδ]) m i
  choose Pm hPm using h
  refine ⟨fun i => Matrix.of (Pm i), fun k => ?_⟩
  refine (coe_eq_sum W b ⟨W.φD T (b k : W.DD T), hφ _ (b k).2⟩).trans (Finset.sum_congr rfl fun m _ => ?_)
  congr 1
  funext i
  exact (hPm i m k).symm
end GlobalTheory.WachFrame
