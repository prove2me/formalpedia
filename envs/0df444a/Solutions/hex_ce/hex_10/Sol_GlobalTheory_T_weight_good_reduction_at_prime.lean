-- Prove2me | solution 1 for GlobalTheory.T.weight_good_reduction_at_prime
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:01:19.423545+00:00
-- url     : https://prove2.me/submissions/42b25280-45e1-4202-8102-b3628ae15da6

import Mathlib
import Definitions.hex_cd.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightGoodReductionAtPrime
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_18.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightGoodReductionAtPrimeStatement
import Theorems.hex_79.hex_02.Thm_GlobalTheory_CocycleCount_cocycles_finite_ncard_le
import Theorems.hex_87.hex_df.Thm_GlobalTheory_Cyc_exists_mem_GK_chi_pow_ne_one
import Theorems.hex_e1.hex_df.Thm_GlobalTheory_Cyc_locLat_isOpen
import Theorems.hex_d0.hex_52.Thm_GlobalTheory_HfZero_z1f_le_b1
import Theorems.hex_45.hex_40.Thm_GlobalTheory_LineLattice_lattice_rank_one
import Theorems.hex_6d.hex_25.Thm_GlobalTheory_LocalIntegers_good_integers
import Theorems.hex_bb.hex_d1.Thm_GlobalTheory_QuotientLatticeTorsion_quotient_lattice_torsion
import Theorems.hex_b1.hex_74.Thm_GlobalTheory_TwistTors_BD_ne_bot
import Theorems.hex_78.hex_44.Thm_GlobalTheory_TwistTors_HfD_div
import Theorems.hex_f1.hex_b8.Thm_GlobalTheory_TwistTors_HfD_eq_BD
import Theorems.hex_03.hex_bb.Thm_GlobalTheory_TwistTors_HfD_le
import Theorems.hex_b8.hex_c3.Thm_GlobalTheory_TwistTors_actD_mul
import Theorems.hex_7c.hex_d8.Thm_GlobalTheory_TwistTors_actD_one
import Theorems.hex_06.hex_de.Thm_GlobalTheory_TwistTors_exists_unr
import Theorems.hex_a7.hex_bf.Thm_GlobalTheory_TwistTors_fixed_points_trivial_of_scalar_action_ne_one
import Theorems.hex_d2.hex_70.Thm_GlobalTheory_TwistTors_lc_act
import Theorems.hex_30.hex_cf.Thm_GlobalTheory_TwistTors_length_le_of_card
import Theorems.hex_da.hex_9e.Thm_GlobalTheory_TwistTors_toCoc_inj
import Theorems.hex_26.hex_ac.Thm_GlobalTheory_UnramifiedClasses_HfD_eq_unramified
import Theorems.hex_8c.hex_95.Thm_GlobalTheory_exists_topologicalClosure_zpowers_sup_inertia
import Theorems.hex_d3.hex_1e.Thm_GlobalTheory_isDR_and_DdR_le_Fil_zero_of_twist
import Theorems.hex_a3.hex_a9.Thm_GlobalTheory_length_torsionBy_quotient_divisible_le
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
namespace GlobalTheory.TwistTors
section Abstract
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K] [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K] {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B] [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR] [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] (PD : PeriodData G Qp K₀ K B BdR)
  [TopologicalSpace Qp] {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] {O : Type} [CommRing O] [Algebra O LL]
omit [TopologicalSpace Qp]
theorem quot_torsion [IsDomain O] [IsFractionRing O LL] (T : LocLat G Qp LL O)
    (w : T.V ⧸ T.L.T) : ∃ b : O, b ≠ 0 ∧ b • w = 0 := by
  first
  | exact @_root_.GlobalTheory.QuotientLatticeTorsion.quotient_lattice_torsion
  | exact _root_.GlobalTheory.QuotientLatticeTorsion.quotient_lattice_torsion
  | (apply _root_.GlobalTheory.QuotientLatticeTorsion.quotient_lattice_torsion <;> assumption)
  | (intros; apply _root_.GlobalTheory.QuotientLatticeTorsion.quotient_lattice_torsion <;> assumption)
  | (intros; apply @_root_.GlobalTheory.QuotientLatticeTorsion.quotient_lattice_torsion <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.QuotientLatticeTorsion.quotient_lattice_torsion ..)
end Abstract
end GlobalTheory.TwistTors
end
end
section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
namespace GlobalTheory.TwistTors
section Abstract
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K] [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K] {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B] [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR] [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] (PD : PeriodData G Qp K₀ K B BdR)
  [TopologicalSpace Qp] {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] {O : Type} [CommRing O] [Algebra O LL]
omit [TopologicalSpace Qp]
theorem Z1D_torsion [CompactSpace G] [IsDomain O] [IsFractionRing O LL] (T : LocLat G Qp LL O)
    {c : G → T.V ⧸ T.L.T} (hc : c ∈ divisibleCocycles T.L) : ∃ b : O, b ≠ 0 ∧ b • c = 0 := by
  classical
  choose b hb hw using quot_torsion T
  have hfin := hc.1.range_finite
  refine ⟨∏ w ∈ hfin.toFinset, b w, Finset.prod_ne_zero_iff.2 fun w _ => hb w, ?_⟩
  funext g
  obtain ⟨k, hk⟩ : b (c g) ∣ ∏ w ∈ hfin.toFinset, b w :=
    Finset.dvd_prod_of_mem _ (by simp)
  rw [Pi.smul_apply, hk, mul_comm, mul_smul, hw, smul_zero]; rfl
end Abstract
end GlobalTheory.TwistTors
end
end
section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
namespace GlobalTheory.TwistTors
section Abstract
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K] [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K] {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B] [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR] [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] (PD : PeriodData G Qp K₀ K B BdR)
  [TopologicalSpace Qp] {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] {O : Type} [CommRing O] [Algebra O LL]
theorem len_part [CompactSpace G] (hO : GoodO (Qp := Qp) LL O) (T : LocLat G Qp LL O)
    (h1 : Module.finrank LL T.V = 1) (p r d : ℕ) (ha : (p : O) ^ r ≠ 0)
    [Finite (O ⧸ Ideal.span {(p : O) ^ r})]
    (heul : ∀ (M : Type) [AddCommGroup M] [Finite M] (a : G → M →+ M), (∀ m, a 1 m = m) →
      (∀ g h m, a (g * h) m = a g (a h m)) → (∀ m : M, p ^ r • m = 0) →
      (∀ m, IsLocallyConstant fun g => a g m) →
      {c : G → M | IsLocallyConstant c ∧ ∀ g h, c (g * h) = c g + a g (c h)}.Finite ∧
      {c : G → M | IsLocallyConstant c ∧ ∀ g h, c (g * h) = c g + a g (c h)}.ncard ≤
        Nat.card M ^ (d + 2))
    (hne : HfD PD T.L ≠ ⊥) :
    Module.length O ↥(Submodule.torsionBy O (DivisibleCohomology T.L ⧸ divisibleFiniteCohomology PD T.L) ((p : O) ^ r)) ≤
      ((d + 1 : ℕ) : ℕ∞) * Module.length O (O ⧸ Ideal.span {(p : O) ^ r}) := by
  have hT := GlobalTheory.Cyc.locLat_isOpen hO T
  obtain ⟨⟨hdom, hdvr, hfr⟩, -⟩ := hO
  obtain ⟨-, he⟩ := GlobalTheory.LineLattice.lattice_rank_one T.L h1
  obtain ⟨e⟩ := he _ ha
  haveI : Finite ↥(Submodule.torsionBy O (T.V ⧸ T.L.T) ((p : O) ^ r)) :=
    Finite.of_equiv _ e.toEquiv.symm
  obtain ⟨hfin, hcard⟩ := heul _ (actTors T ((p : O) ^ r))
    (fun m => Subtype.ext (actD_one T m.1)) (fun g h m => Subtype.ext (actD_mul T g h m.1))
    (fun m => Subtype.ext (by
      have := (Submodule.mem_torsionBy_iff _ _).1 m.2
      change p ^ r • m.1 = 0
      rw [← Nat.cast_smul_eq_nsmul O, Nat.cast_pow]
      exact this))
    (fun m => lc_sub (lc_act T hT m.1))
  haveI := hfin.to_subtype
  haveI : Finite ↥(Submodule.torsionBy O ↥(divisibleCocycles T.L) ((p : O) ^ r)) :=
    Finite.of_injective _ (toCoc_inj T _)
  let π : ↥(divisibleCocycles T.L) →ₗ[O] (DivisibleCohomology T.L ⧸ divisibleFiniteCohomology PD T.L) :=
    (divisibleFiniteCohomology PD T.L).mkQ ∘ₗ Submodule.mkQ _
  have hπ : ∀ c, π c = 0 ↔ c.1 ∈ HfD PD T.L := by
    intro c
    change Submodule.Quotient.mk _ = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨c', hc', h⟩
      have h0 : c' - c ∈ (BD T.L).comap (divisibleCocycles T.L).subtype := (Submodule.Quotient.eq _).1 h
      have h2 : c'.1 - c.1 ∈ BD T.L := h0
      have h3 : c'.1 - c.1 ∈ HfD PD T.L := Submodule.mem_sup_right h2
      have := Submodule.sub_mem _ (show c'.1 ∈ HfD PD T.L from hc') h3
      rwa [sub_sub_cancel] at this
    · intro hc
      exact ⟨c, hc, rfl⟩
  refine GlobalTheory.length_torsionBy_quotient_divisible_le O _ _ π
    ((Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)) ?_ ?_ _ ha (d + 1) ?_
  · intro b hb x hx
    obtain ⟨y, hy, h⟩ := HfD_div PD T hb ((hπ x).1 hx)
    exact ⟨⟨y, HfD_le PD T hT hy⟩, (hπ _).2 hy, Subtype.ext h⟩
  · obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨b, hb, h⟩ := Z1D_torsion T (HfD_le PD T hT hx)
    exact ⟨⟨x, HfD_le PD T hT hx⟩, fun h0 => hx0 (congrArg Subtype.val h0), (hπ _).2 hx, b, hb,
      Subtype.ext h⟩
  · refine length_le_of_card O _ _ _ ?_
    rw [← Nat.card_congr e.toEquiv]
    exact (Nat.card_le_card_of_injective _ (toCoc_inj T _)).trans hcard
end Abstract
end GlobalTheory.TwistTors
end
end
section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
namespace GlobalTheory.TwistTors
theorem tbe_of (S : Sit) [TopologicalSpace S.Qp] [CompactSpace S.G] [IsTopologicalGroup S.G]
    [IsTopologicalRing S.LL] (hO : GoodO (Qp := S.Qp) S.LL S.O)
    (hfin : ∀ n : ℕ, Finite (S.O ⧸ Ideal.span {((S.PD.p : ℕ) : S.O) ^ n}))
    (hp : ((S.PD.p : ℕ) : S.O) ≠ 0)
    (h5 : TateFilteredInvariants S.PD) (h7 : fontCore S.PD) (hbk : bkADim S.PD)
    (heul : ∀ (r : ℕ) (M : Type) [AddCommGroup M] [Finite M] (a : S.G → M →+ M), (∀ m, a 1 m = m) →
      (∀ g h m, a (g * h) m = a g (a h m)) → (∀ m : M, S.PD.p ^ r • m = 0) →
      (∀ m, IsLocallyConstant fun g => a g m) →
      {c : S.G → M | IsLocallyConstant c ∧ ∀ g h, c (g * h) = c g + a g (c h)}.Finite ∧
      {c : S.G → M | IsLocallyConstant c ∧ ∀ g h, c (g * h) = c g + a g (c h)}.ncard ≤
        Nat.card M ^ (Module.finrank S.Qp S.K + 2))
    (hchi : ∀ e : ℕ, 0 < e → ∃ g : S.G, (S.PD.χ g : S.Qp) ^ e ≠ 1)
    (φ : S.G) (hφ : (Subgroup.zpowers φ ⊔ S.IK).topologicalClosure = ⊤)
    (δ : S.G → S.LL) (hδ : δ ∈ finiteCocycles S.PD (1 : Representation S.LL S.G S.LL))
    (hδI : ∀ g ∈ S.IK, δ g = 0) (hδ0 : δ ≠ 0) : TBeAt S := by
  intro e Ve h1 hχ
  obtain ⟨hDR, hFil⟩ := GlobalTheory.isDR_and_DdR_le_Fil_zero_of_twist S.PD Ve.ρ e hχ
  have hpos : 0 < e → HfD S.PD Ve.L = BD Ve.L ∧ BD Ve.L ≠ ⊥ := by
    intro he
    obtain ⟨g, hg1⟩ := hchi e he
    have hu : ((algebraMap S.Qp S.LL (S.PD.χ g : S.Qp))⁻¹) ^ e ≠ 1 := by
      rw [inv_pow, Ne, inv_eq_one, ← map_pow, map_eq_one_iff _ (algebraMap S.Qp S.LL).injective]
      exact hg1
    exact ⟨HfD_eq_BD S.PD Ve (GlobalTheory.HfZero.z1f_le_b1 S.PD h5 h7 hO (toG Ve) hDR hFil
      (fixed_points_trivial_of_scalar_action_ne_one Ve _ _ hu (hχ _))), BD_ne_bot hO Ve h1 _ _ hu (hχ _)⟩
  have hzero : e = 0 → HfD S.PD Ve.L ≠ ⊥ ∧ ∀ c : S.G → Ve.V ⧸ Ve.L.T, c ∈ HfD S.PD Ve.L ↔
      (c ∈ divisibleCocycles Ve.L ∧ ∃ x, ∀ g ∈ S.IK, c g = actD Ve.L g x - x) := by
    rintro rfl
    simp only [pow_zero, one_smul] at hχ
    have htop : H0V Ve.ρ = ⊤ := by
      rw [eq_top_iff]
      intro x _
      refine (Submodule.mem_iInf _).2 fun g => ?_
      rw [LinearMap.mem_ker, LinearMap.sub_apply, hχ, LinearMap.id_apply, sub_self]
    have hdim : ((Module.finrank S.LL (FiniteCohomology S.PD Ve.ρ) : ℕ) : ℤ) =
        Module.finrank S.LL ↥(H0V Ve.ρ) + ((Module.finrank S.LL ↥(DdR S.PD Ve.ρ) : ℤ) -
          Module.finrank S.LL ↥(DdR S.PD Ve.ρ ⊓ FilV S.PD (LL := S.LL) (V := Ve.V) 0)) :=
      hbk _ _ hO (toG Ve) hDR
    rw [inf_eq_left.2 hFil, sub_self, add_zero, htop, finrank_top, h1] at hdim
    exact GlobalTheory.UnramifiedClasses.HfD_eq_unramified S.PD hO Ve h1 hχ (by exact_mod_cast hdim) S.IK φ hφ δ hδ hδI hδ0
  refine ⟨fun n => ?_, fun he => (hpos he).1, fun he => (hzero he).2⟩
  have hne : HfD S.PD Ve.L ≠ ⊥ := by
    rcases Nat.eq_zero_or_pos e with he | he
    · exact (hzero he).1
    · rw [(hpos he).1]; exact (hpos he).2
  haveI := hfin n
  haveI : IsDomain S.O := hO.1.1
  have key := len_part S.PD hO Ve h1 S.PD.p n (Module.finrank S.Qp S.K) (pow_ne_zero n hp)
    (heul n) hne
  have hord : Module.length S.O (S.O ⧸ Ideal.span {((S.PD.p : ℕ) : S.O) ^ n}) =
      n • Module.length S.O (S.O ⧸ Ideal.span {((S.PD.p : ℕ) : S.O)}) :=
    Ring.ord_pow (mem_nonZeroDivisors_of_ne_zero hp) n
  unfold lenOl
  rw [Nat.cast_mul, mul_assoc, ← nsmul_eq_mul n, ← hord]
  exact key
end GlobalTheory.TwistTors
end
end
section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
namespace GlobalTheory.TwistTors
theorem twist_torsion_facts : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), admitted D HW F → Conclusion5 D → ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let S := sit D.loc HW l (D.locA l) K s LL h; let E : S.Comparison₂ := ((F l).E K s LL h).tie; TBeAt S := by
  intro D HW F hA hB l _ K s LL h S E
  obtain ⟨-, hA2, -, hA4, hA5, -, hA7, -, -⟩ := hA
  obtain ⟨hO, hfin⟩ := GlobalTheory.LocalIntegers.good_integers l LL
  haveI := K.2
  have hc : CompactSpace ↥(GK K) :=
    isCompact_iff_compactSpace.1 (IntermediateField.fixingSubgroup_isClosed K.1).isCompact
  obtain ⟨φ, hφ⟩ := GlobalTheory.exists_topologicalClosure_zpowers_sup_inertia l K
  obtain ⟨δ, hδ, hδI, hδ0⟩ := exists_unr D l K LL
  have hp : S.PD.p = l := (D.loc l).PD_p K
  have hl0 : ((l : ℕ) : ↥(OL LL)) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  letI : TopologicalSpace S.Qp := (inferInstance : TopologicalSpace ℚ_[l])
  haveI : CompactSpace S.G := hc
  haveI : IsTopologicalGroup S.G := (inferInstance : IsTopologicalGroup ↥(GK K))
  haveI : IsTopologicalRing S.LL := hO.2.2.2.1
  refine tbe_of S hO ?_ ?_ (hA5 l K) (hA7 l K) (hB l K).2.1 ?_ ?_ φ hφ δ hδ hδI hδ0
  · rw [hp]; exact hfin
  · rw [hp]; exact hl0
  · rw [hp]; exact GlobalTheory.CocycleCount.cocycles_finite_ncard_le hA2 hA4 l K
  · intro e he
    obtain ⟨g, hg, hg1⟩ := GlobalTheory.Cyc.exists_mem_GK_chi_pow_ne_one l (D.loc l).χQ (D.loc l).χQ_cyc K e he
    refine ⟨⟨g, hg⟩, ?_⟩
    have := (D.loc l).PD_χ K ⟨g, hg⟩
    change (((D.loc l).PD K).χ ⟨g, hg⟩ : ℚ_[l]) ^ e ≠ 1
    rw [this]
    exact hg1
end GlobalTheory.TwistTors
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), admitted D HW F → Conclusion5 D → ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let S := sit D.loc HW l (D.locA l) K s LL h; let E : S.Comparison₂ := ((F l).E K s LL h).tie; TBeAt S := by
  first | exact @GlobalTheory.TwistTors.twist_torsion_facts | exact GlobalTheory.TwistTors.twist_torsion_facts | (intros; apply GlobalTheory.TwistTors.twist_torsion_facts <;> assumption)
