-- Prove2me | solution 1 for GlobalTheory.H1fGeneratorBoundAlt.generatorBound_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:04:55.841993+00:00
-- url     : https://prove2.me/submissions/de31c208-0a27-4d17-86f3-38a739202c9b

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_25.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_BlochKatoGeneratorBound
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_ed.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SecondTwistSmallIffExactlyAtAndFinClause
import Definitions.hex_d2.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IotaInjOfTensorInj
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_H1fGeneratorsBis
import Definitions.hex_8c.hex_82.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraTer
import Definitions.hex_bc.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryMemBlochKatoCocycles
import Theorems.hex_68.hex_a3.Thm_GlobalTheory_H1fGeneratorBoundAlt_finrank_lattice
import Theorems.hex_41.hex_1c.Thm_GlobalTheory_H1fGeneratorBoundAlt_sum_finrank_DdRE_le
import Theorems.hex_0d.hex_0e.Thm_GlobalTheory_H1fGeneratorBoundAlt_exists_generators_H1fT
import Theorems.hex_6d.hex_06.Thm_GlobalTheory_H1fGeneratorBoundAlt_h0_mod_uniformizer_le_rank
import Theorems.hex_e1.hex_df.Thm_GlobalTheory_Cyc_locLat_isOpen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.H1fGeneratorBoundAlt
open Module
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.IndefiniteRowSideFullHecke.GaloisLatticeModuleActions TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL O : Type} [Field LL] [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL]
namespace GlobalTheory.H1fGeneratorBoundAlt
theorem _root_.solution [CharZero Qp] [CompactSpace G] [Fintype (K →ₐ[Qp] LL)]
    (hO : GoodO (Qp := Qp) LL O) (hs : Splits (Qp := Qp) (K := K) LL) (hBK : BlochKatoDim PD LL)
    (hfin : TateFiniteness PD) {ϖ : O} (hϖ : Irreducible ϖ) (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ)
    (hfd : Module.Finite LL ↥(DdR PD T.ρ))
    (h2 : finrank LL ↥(DdR PD T.ρ) ≤ finrank Qp K * finrank LL T.V) : GeneratorBound PD T ϖ := by
  obtain ⟨hD, hDVR, hF⟩ := hO.1
  haveI : IsTopologicalAddGroup T.V := IsModuleTopology.topologicalAddGroup LL T.V
  haveI : Module.Finite O (LatticeCohomology T.L) := hfin _ _ hO (toGRep T) T.L
  obtain ⟨m, ⟨s, hs', hc⟩, hm⟩ :=
    exists_generators_H1fT PD T.L T.cont (GlobalTheory.Cyc.locLat_isOpen hO T) hϖ
  have h1 := hBK hs T.V T.ρ T.cont hT
  have h3 := sum_finrank_DdRE_le PD (ρ := T.ρ)
  have h4 : ∑ τ : K →ₐ[Qp] LL, ((finrank LL ↥(DdRE PD T.ρ τ) : ℤ) - finrank LL ↥(FildR PD T.ρ τ 0)) ≤
      ((∑ τ : K →ₐ[Qp] LL, finrank LL ↥(DdRE PD T.ρ τ) : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun τ _ => sub_le_self _ (Nat.cast_nonneg _)
  have h5 := h0_mod_uniformizer_le_rank T.L hϖ
  rw [← finrank_lattice T.L] at h2
  refine ⟨⟨s, hs', ?_⟩, ?_⟩
  · omega
  · rw [add_mul, one_mul]
    omega
end GlobalTheory.H1fGeneratorBoundAlt
