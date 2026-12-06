-- Prove2me | solution 1 for GlobalTheory.LevelCompare.pull_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:48:25.969173+00:00
-- url     : https://prove2.me/submissions/d18a82fd-3041-4ead-a6ad-32194589c01e

import Mathlib
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GradedSeries
import Definitions.hex_d8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfSumSmul
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanIsLinesOfGraded
import Definitions.hex_a0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffEqOfApply
import Definitions.hex_79.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AntitoneFiltrationExistsAdaptedLinearIndepSet
import Definitions.hex_00.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltration
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
import Definitions.hex_05.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLevelExpansionAtRootOfUnity
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_da.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeAtLevelsIffUpToLevel
import Theorems.hex_c3.hex_3b.Thm_GlobalTheory_LevelCompare_serSpan_eq_std_iff
import Theorems.hex_eb.hex_df.Thm_GlobalTheory_LevelCompare_exists_div
import Theorems.hex_57.hex_c3.Thm_GlobalTheory_LevelCompare_div_mem_iff
import Theorems.hex_5b.hex_b9.Thm_GlobalTheory_LevelCompare_div_coeff
import Theorems.hex_13.hex_90.Thm_GlobalTheory_LevelCompare_toDR_Dlet
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelCompare
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.DeltaInvariantLattices TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachTie GlobalTheory.SenLines
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (i : ZMod n) (ζ : LL)
namespace GlobalTheory.LevelCompare
theorem _root_.solution [FiniteDimensional LL ↥(ιDi W T i)] {w : LL⟦X⟧} (hw : IsUnit w) (hQ : W.lev i ζ W.Q = X * w) :
    phiNlev W T i ζ = shiftSer 0 (toDR (PD := PD) T (Dlet W T i)) ↔
      (∀ (x : ↥(W.N T)) (k : ℕ) (hk : W.Q ^ k • W.φD T x ∈ W.N T) (j : ℤ),
        W.levN T i ζ ⟨_, hk⟩ j ∈ ιDi W T i ∧ (j < k → W.levN T i ζ ⟨_, hk⟩ j = 0)) ∧
      Submodule.span LL {w | ∃ (x : ↥(W.N T)) (k : ℕ) (hk : W.Q ^ k • W.φD T x ∈ W.N T),
        w = W.levN T i ζ ⟨_, hk⟩ k} = ιDi W T i := by
  have hw0 : constantCoeff w ≠ 0 := (isUnit_iff_constantCoeff.1 hw).ne_zero
  have hex : ∀ (x : ↥(W.N T)) (k : ℕ) (hk : W.Q ^ k • W.φD T x ∈ W.N T),
      ∃ u ∈ {u | ∃ y ∈ W.N T, IsExpansion W T i ζ (W.φD T y) u},
        serMul ((X * w) ^ k) u = W.levN T i ζ ⟨_, hk⟩ := fun x k hk => by
    obtain ⟨u, hu, h⟩ := exists_div hw k (W.levN_supp T i ζ ⟨_, hk⟩)
    exact ⟨u, ⟨x, x.2, hu, k, hk, by rw [map_pow, hQ, h]⟩, h⟩
  rw [toDR_Dlet, phiNlev, serSpan_eq_std_iff _ _ (by rintro _ ⟨x, -, h⟩; exact h.1)]
  have h1 : (∀ y ∈ {u | ∃ y ∈ W.N T, IsExpansion W T i ζ (W.φD T y) u}, y ∈ shiftSer 0 (ιDi W T i)) ↔
      ∀ (x : ↥(W.N T)) (k : ℕ) (hk : W.Q ^ k • W.φD T x ∈ W.N T) (j : ℤ),
        W.levN T i ζ ⟨_, hk⟩ j ∈ ιDi W T i ∧ (j < k → W.levN T i ζ ⟨_, hk⟩ j = 0) := by
    constructor
    · intro h x k hk j
      obtain ⟨u, hu, e⟩ := hex x k hk
      have := (div_mem_iff hw k hu.choose_spec.2.1 _).1 (h u hu)
      rw [e] at this
      exact ⟨this.2 j, fun hj => this.1 j (by omega)⟩
    · rintro h u ⟨x, hx, hu, k, hk, e⟩
      rw [map_pow, hQ] at e
      rw [div_mem_iff hw k hu, e]
      exact ⟨fun j hj => (h ⟨x, hx⟩ k hk j).2 (by omega), fun j => (h ⟨x, hx⟩ k hk j).1⟩
  rw [← h1]
  refine and_congr_right fun h => Eq.congr_left (le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_))
  · rintro _ ⟨u, ⟨x, hx, hu, k, hk, e⟩, rfl⟩
    rw [map_pow, hQ] at e
    have e2 := congrFun e k
    rw [div_coeff w k (h u ⟨x, hx, hu, k, hk, by rw [map_pow, hQ, e]⟩).1] at e2
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ (pow_ne_zero k hw0), e2]
    exact Submodule.subset_span ⟨⟨x, hx⟩, k, hk, rfl⟩
  · rintro _ ⟨x, k, hk, rfl⟩
    obtain ⟨u, hu, e⟩ := hex x k hk
    rw [← e, div_coeff w k (h u hu).1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, hu, rfl⟩)
end GlobalTheory.LevelCompare
