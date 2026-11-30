-- Prove2me | solution 1 for PositivityTheory.Xgn.A_plucker_frame.genDual_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:29:29.566876+00:00
-- url     : https://prove2.me/submissions/fca47ba0-3c59-4e07-b708-384aafce36cd

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_68.hex_5e.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XMinorGraded
import Definitions.hex_c8.hex_a8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XBundleOfFamily
import Definitions.hex_20.hex_d6.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPullLine
import Definitions.hex_97.hex_a5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPluckerFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
namespace PositivityTheory.Xgn.A_plucker_frame
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (restrictChart)
open ReciprocityTheory.ChartRestriction.G.Geo (div_mem_chartRing)
private theorem unit_lemma' {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω)
    {k : ℕ} (f c : Fin k → Ω) (hf : ∀ l, f l ∈ R) (hc : ∀ l, c l ∈ R) (hs : ∑ l, c l * f l = 1)
    (n : ℕ) : ∃ d : Fin k → Ω, (∀ l, d l ∈ R) ∧ ∑ l, d l * f l ^ n = 1 := by
  let fR : Fin k → R := fun l => ⟨f l, hf l⟩
  have htop : Ideal.span (Set.range fR) = ⊤ := by
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun]
    refine ⟨fun l => ⟨c l, hc l⟩, ?_⟩
    apply Subtype.ext
    simp [fR, hs]
  have h2 := Ideal.span_pow_eq_top _ htop n
  rw [← Set.range_comp] at h2
  have h3 : (1 : R) ∈ Ideal.span (Set.range ((fun x : R => x ^ n) ∘ fR)) := by
    rw [h2]
    trivial
  rw [Ideal.mem_span_range_iff_exists_fun] at h3
  obtain ⟨d, hd⟩ := h3
  refine ⟨fun l => (d l : Ω), fun l => (d l).2, ?_⟩
  have := congrArg (fun x : R => (x : Ω)) hd
  simpa [fR] using this
private theorem mem_of_loc_lemma_2 {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω)
    {k : ℕ} (f c : Fin k → Ω) (hf : ∀ l, f l ∈ R) (hc : ∀ l, c l ∈ R) (hs : ∑ l, c l * f l = 1)
    (t : Ω) (ht : ∀ l, ∃ n, f l ^ n * t ∈ R) : t ∈ R := by
  choose n hn using ht
  obtain ⟨d, hd, hsum⟩ := unit_lemma' R f c hf hc hs (Finset.univ.sup n)
  have key : t = ∑ l, d l * f l ^ (Finset.univ.sup n - n l) * (f l ^ n l * t) := by
    calc t = (∑ l, d l * f l ^ (Finset.univ.sup n)) * t := by rw [hsum, one_mul]
    _ = _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← pow_sub_mul_pow (f l) (Finset.le_sup (Finset.mem_univ l))]
      ring
  rw [key]
  exact Subalgebra.sum_mem _ fun l _ =>
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hd l) (Subalgebra.pow_mem _ (hf l) _)) (hn l)
private theorem exists_pow_mul_basis_repr_mem {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω)
    {E : Type} [AddCommGroup E] [Module Ω E] (N : ℕ) (L : AddSubgroup E)
    {k : ℕ} (f c : Fin k → Ω) (hf : ∀ l, f l ∈ R) (hc : ∀ l, c l ∈ R) (hs : ∑ l, c l * f l = 1)
    (b : Fin k → Fin N → E) (hbli : ∀ l, LinearIndependent Ω (b l))
    (hbsp : ∀ l, Submodule.span Ω (Set.range (b l)) = ⊤)
    (hbiff : ∀ l (e : E), (∃ n : ℕ, f l ^ n • e ∈ L) ↔
      ∃ a : Fin N → Ω, (∀ q, ∃ n : ℕ, f l ^ n * a q ∈ R) ∧ e = ∑ q, a q • b l q) (l : Fin k) :
    ∃ m : ℕ, ∀ e ∈ L, ∀ q, f l ^ m * (Module.Basis.mk (hbli l) (hbsp l).ge).repr e q ∈ R := by
  let B : ∀ l, Module.Basis (Fin N) Ω E := fun l => Module.Basis.mk (hbli l) (hbsp l).ge
  have hB : ∀ l q, B l q = b l q := fun l q => Module.Basis.mk_apply _ _ _
  have hcoord : ∀ l (a : Fin N → Ω) q, (B l).repr (∑ q', a q' • b l q') q = a q := by
    intro l a q
    have h1 : (∑ q', a q' • b l q') = ∑ q', a q' • B l q' := by simp only [hB]
    rw [h1, Module.Basis.repr_sum_self]
  have hloc : ∀ l, ∀ e ∈ L, ∀ q, ∃ n, f l ^ n * (B l).repr e q ∈ R := by
    intro l e he q
    obtain ⟨a, ha, he'⟩ := (hbiff l e).1 ⟨0, by simpa using he⟩
    rw [he', hcoord]
    exact ha q
  have hgen : ∀ l' q', ∃ n, f l' ^ n • b l' q' ∈ L := by
    intro l' q'
    refine (hbiff l' (b l' q')).2 ⟨Pi.single q' 1, fun q => ⟨0, ?_⟩, ?_⟩
    · by_cases h : q = q'
      · subst h
        simpa using R.one_mem
      · simp [Pi.single_apply, h]
    · simp [Pi.single_apply]
  choose n₁ hn₁ using hgen
  have h2 : ∀ l l' q' q, ∃ n, f l ^ n * (B l).repr (f l' ^ n₁ l' q' • b l' q') q ∈ R :=
    fun l l' q' q => hloc l _ (hn₁ l' q') q
  choose n₂ hn₂ using h2
  let m : Fin k → ℕ := fun l => Finset.univ.sup (fun p : Fin k × Fin N × Fin N => n₂ l p.1 p.2.1 p.2.2)
  have hbound : ∀ l l' q' q, f l ^ m l * (B l).repr (f l' ^ n₁ l' q' • b l' q') q ∈ R := by
    intro l l' q' q
    have hle : n₂ l l' q' q ≤ m l :=
      Finset.le_sup (f := fun p : Fin k × Fin N × Fin N => n₂ l p.1 p.2.1 p.2.2) (Finset.mem_univ (l', q', q))
    rw [← pow_sub_mul_pow (f l) hle, mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hf l) _) (hn₂ l l' q' q)
  refine ⟨m l, fun e he q => ?_⟩
  show f l ^ m l * (B l).repr e q ∈ R
  apply mem_of_loc_lemma_2 R f c hf hc hs
  intro l'
  obtain ⟨a, ha, he'⟩ := (hbiff l' e).1 ⟨0, by simpa using he⟩
  choose n₃ hn₃ using ha
  refine ⟨Finset.univ.sup n₃ + Finset.univ.sup (n₁ l'), ?_⟩
  have hexp : f l' ^ (Finset.univ.sup n₃ + Finset.univ.sup (n₁ l')) * (f l ^ m l * (B l).repr e q) =
      ∑ q', (f l' ^ (Finset.univ.sup n₃ - n₃ q') * (f l' ^ n₃ q' * a q')) *
        (f l' ^ (Finset.univ.sup (n₁ l') - n₁ l' q') *
          (f l ^ m l * (B l).repr (f l' ^ n₁ l' q' • b l' q') q)) := by
    rw [he']
    simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q' _ => ?_
    have e1 := pow_sub_mul_pow (f l') (Finset.le_sup (f := n₃) (Finset.mem_univ q'))
    have e2 := pow_sub_mul_pow (f l') (Finset.le_sup (f := n₁ l') (Finset.mem_univ q'))
    rw [pow_add, ← e1, ← e2]
    ring
  rw [hexp]
  exact Subalgebra.sum_mem _ fun q' _ => Subalgebra.mul_mem _
    (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hf l') _) (hn₃ q'))
    (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hf l') _) (hbound l l' q' q))
end PositivityTheory.Xgn.A_plucker_frame
end

set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_plucker_frame
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (restrictChart)
open ReciprocityTheory.ChartRestriction.G.Geo (div_mem_chartRing)
namespace PositivityTheory.Xgn.A_plucker_frame
theorem _root_.solution {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R₀ R : Subalgebra o Ω)
    (hle : ∀ r ∈ R₀, r ∈ R) {V : Type} [AddCommGroup V] [Module Ω V] {N M : ℕ} (L₀ : AddSubgroup V)
    (hL : LocFree R₀ N L₀) (φ : Fin M → Module.Dual Ω V) (hφ : GenDual R₀ L₀ φ) :
    GenDual R (AddSubgroup.closure {v | ∃ a ∈ R, ∃ e ∈ L₀, v = a • e}) φ := by
  obtain ⟨hsm, k, f, c, hf, hc, hs, hch⟩ := hL
  choose b hbli hbsp hbiff using hch
  refine ⟨fun l v hv => ?_, fun ψ hψ => ?_⟩
  · induction hv using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, ha, e, he, rfl⟩ := hx
      rw [map_smul, smul_eq_mul]
      exact R.mul_mem ha (hle _ (hφ.1 l e he))
    | zero =>
      rw [map_zero]
      exact R.zero_mem
    | add x y _ _ hx hy =>
      rw [map_add]
      exact R.add_mem hx hy
    | neg x _ hx =>
      rw [map_neg]
      exact R.neg_mem hx
  · have hψ0 : ∀ e ∈ L₀, ψ e ∈ R := fun e he =>
      hψ e (AddSubgroup.subset_closure ⟨1, R.one_mem, e, he, (one_smul _ _).symm⟩)
    have hchart : ∀ l, ∃ n : ℕ, ∃ u : Fin M → Ω, (∀ m, u m ∈ R) ∧ f l ^ n • ψ = ∑ m, u m • φ m := by
      intro l
      obtain ⟨m, hm⟩ := exists_pow_mul_basis_repr_mem R₀ N L₀ f c hf hc hs b hbli hbsp hbiff l
      set B := Module.Basis.mk (hbli l) (hbsp l).ge with hBdef
      have hB : ∀ q, B q = b l q := fun q => Module.Basis.mk_apply _ _ _
      have hχ : ∀ q, ∃ u : Fin M → Ω, (∀ m', u m' ∈ R₀) ∧ f l ^ m • B.coord q = ∑ m', u m' • φ m' := by
        intro q
        exact hφ.2 _ (fun v hv => by simpa [Module.Basis.coord_apply] using hm v hv q)
      choose u hu hχeq using hχ
      have hgen : ∀ q, ∃ n, f l ^ n • b l q ∈ L₀ := by
        intro q
        refine (hbiff l (b l q)).2 ⟨Pi.single q 1, fun q' => ⟨0, ?_⟩, ?_⟩
        · by_cases h : q' = q
          · subst h
            simpa using R₀.one_mem
          · simp [Pi.single_apply, h]
        · simp [Pi.single_apply]
      choose n₁ hn₁ using hgen
      have hψb : ∀ q, f l ^ Finset.univ.sup n₁ * ψ (b l q) ∈ R := by
        intro q
        have h1 := hψ0 _ (hn₁ q)
        rw [map_smul, smul_eq_mul] at h1
        rw [← pow_sub_mul_pow (f l) (Finset.le_sup (f := n₁) (Finset.mem_univ q)), mul_assoc]
        exact R.mul_mem (R.pow_mem (hle _ (hf l)) _) h1
      refine ⟨m + Finset.univ.sup n₁, fun m' => ∑ q, f l ^ Finset.univ.sup n₁ * ψ (b l q) * u q m',
        fun m' => R.sum_mem fun q _ => R.mul_mem (hψb q) (hle _ (hu q m')), ?_⟩
      ext v
      have hχv : ∀ q, f l ^ m * B.repr v q = ∑ m', u q m' * φ m' v := by
        intro q
        have := congrArg (fun χ : Module.Dual Ω V => χ v) (hχeq q)
        simpa [Module.Basis.coord_apply] using this
      have hv := B.sum_repr v
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, Finset.sum_mul]
      conv_lhs => rw [← hv]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, hB]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      calc _ = f l ^ Finset.univ.sup n₁ * ψ (b l q) * (f l ^ m * B.repr v q) := by ring
      _ = _ := by
        rw [hχv q, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m' _ => by ring
    choose n u hu hueq using hchart
    obtain ⟨d, hd, hsum⟩ := unit_lemma' R₀ f c hf hc hs (Finset.univ.sup n)
    refine ⟨fun m' => ∑ l, d l * f l ^ (Finset.univ.sup n - n l) * u l m',
      fun m' => R.sum_mem fun l _ => R.mul_mem (R.mul_mem (hle _ (hd l)) (R.pow_mem (hle _ (hf l)) _)) (hu l m'), ?_⟩
    calc ψ = (∑ l, d l * f l ^ (Finset.univ.sup n)) • ψ := by rw [hsum, one_smul]
    _ = ∑ l, (d l * f l ^ (Finset.univ.sup n - n l)) • (f l ^ n l • ψ) := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_smul, mul_assoc, pow_sub_mul_pow (f l) (Finset.le_sup (Finset.mem_univ l))]
    _ = _ := by
      simp only [hueq, Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
end PositivityTheory.Xgn.A_plucker_frame
