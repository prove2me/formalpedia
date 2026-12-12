-- Prove2me | solution 1 for VSPSqrt.corollary_7_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:39:46.98982+00:00
-- url     : https://prove2.me/submissions/00840756-701d-4c0f-894d-48e42348cb6e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_79.hex_e8.Def_VSPSqrt_Bulk
import Theorems.hex_c9.hex_1d.Thm_VSPSqrt_proposition_7_1

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal

namespace VSPSqrt.Cor72Aux

variable {N r : ℕ}

/-- The coordinate `w_i = Y_i + i Z_i`. -/
noncomputable def w (q : Vec N × Vec N) (i : Fin N) : ℂ := (q.1 i : ℂ) + I * (q.2 i : ℂ)

lemma continuous_w (i : Fin N) : Continuous fun q : Vec N × Vec N => w q i := by
  unfold w
  have h1 : Continuous fun q : Vec N × Vec N => q.1 i :=
    ((PiLp.continuous_apply 2 _ i).comp continuous_fst)
  have h2 : Continuous fun q : Vec N × Vec N => q.2 i :=
    ((PiLp.continuous_apply 2 _ i).comp continuous_snd)
  exact (continuous_ofReal.comp h1).add (continuous_const.mul (continuous_ofReal.comp h2))

/-- The monomial `∏_j w_{idx j}`. -/
noncomputable def mono (idx : Fin r → Fin N) (q : Vec N × Vec N) : ℂ := ∏ j, w q (idx j)

lemma continuous_mono (idx : Fin r → Fin N) : Continuous (mono idx) :=
  continuous_finsetProd _ fun j _ => continuous_w (idx j)

/-- The block evaluation `⟨z, w^{⊗ g}⟩` of a test tensor indexed by the slots of `g`. -/
noncomputable def blockEval (g : Finset (Fin r)) (z : ((a : g) → Fin N) → ℂ)
    (q : Vec N × Vec N) : ℂ :=
  ∑ β, z β * ∏ a : g, w q (β a)

lemma continuous_blockEval (g : Finset (Fin r)) (z : ((a : g) → Fin N) → ℂ) :
    Continuous (blockEval g z) :=
  continuous_finsetSum _ fun β _ =>
    continuous_const.mul (continuous_finsetProd _ fun a _ => continuous_w (β a))

/-- Re-indexing a block test tensor by `Fin |g|`. -/
noncomputable def reindex (g : Finset (Fin r)) (z : ((a : g) → Fin N) → ℂ) :
    (Fin g.card → Fin N) → ℂ :=
  fun γ => z (fun a => γ (g.equivFin a))

lemma blockEval_eq (g : Finset (Fin r)) (z : ((a : g) → Fin N) → ℂ) (q : Vec N × Vec N) :
    blockEval g z q = cTensorEval (reindex g z) q.1 q.2 := by
  set e := g.equivFin
  let E : (Fin g.card → Fin N) ≃ ((a : g) → Fin N) := e.symm.arrowCongr (Equiv.refl _)
  unfold blockEval cTensorEval reindex
  rw [← Equiv.sum_comp E]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have hE : E γ = fun a => γ (e a) := by
    funext a; simp [E, Equiv.arrowCongr_apply]
  rw [hE]
  congr 1
  exact Equiv.prod_comp e (fun j => w q (γ j))

lemma reindex_norm (g : Finset (Fin r)) (z : ((a : g) → Fin N) → ℂ) :
    ∑ γ, ‖reindex g z γ‖ ^ 2 = ∑ β, ‖z β‖ ^ 2 := by
  set e := g.equivFin
  let E : (Fin g.card → Fin N) ≃ ((a : g) → Fin N) := e.symm.arrowCongr (Equiv.refl _)
  rw [← Equiv.sum_comp E]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have hE : E γ = fun a => γ (e a) := by
    funext a; simp [E, Equiv.arrowCongr_apply]
  rw [hE]; rfl

/-- Two values of a dependent family agree when the indices agree. -/
lemma dep_congr {P : Finset (Finset (Fin r))} (B : (g : P) → ((g.1 : Finset (Fin r)) → Fin N))
    (g g' : P) (h : g = g') (a : g.1) (a' : g'.1) (ha : (a : Fin r) = a') : B g a = B g' a' := by
  subst h; congr; exact Subtype.ext ha

/-- The multilinear identity: pairing the Wick monomials against `⊗_g y^g`. -/
lemma key_identity (J : Finpartition (Finset.univ : Finset (Fin r)))
    (y : (g : Finset (Fin r)) → ((a : g) → Fin N) → ℂ) (q : Vec N × Vec N) :
    ∑ idx : Fin r → Fin N, (∏ g ∈ J.parts, y g (fun a => idx a)) * mono idx q =
      ∏ g ∈ J.parts, blockEval g (y g) q := by
  classical
  set P := J.parts
  -- split the monomial along the blocks
  have hmono : ∀ idx : Fin r → Fin N, mono idx q = ∏ g ∈ P, ∏ a : g, w q (idx a) := by
    intro idx
    unfold mono
    have h1 : ∏ j, w q (idx j) = ∏ j ∈ P.biUnion id, w q (idx j) := by rw [J.biUnion_parts]
    rw [h1, Finset.prod_biUnion J.disjoint]
    refine Finset.prod_congr rfl fun g _ => ?_
    exact (Finset.prod_coe_sort g (fun j => w q (idx j))).symm
  have hL : ∀ idx : Fin r → Fin N, (∏ g ∈ P, y g (fun a => idx a)) * mono idx q =
      ∏ g : P, (y g.1 (fun a => idx a) * ∏ a : g.1, w q (idx a)) := by
    intro idx
    rw [hmono, ← Finset.prod_mul_distrib]
    exact (Finset.prod_coe_sort P (fun g => y g (fun a => idx a) * ∏ a : g, w q (idx a))).symm
  simp only [hL]
  rw [← Finset.prod_coe_sort P (fun g => blockEval g (y g) q)]
  unfold blockEval
  rw [Fintype.prod_sum (fun (g : P) (β : (a : g.1) → Fin N) => y g.1 β * ∏ a : g.1, w q (β a))]
  -- the restriction map is a bijection
  let res : (Fin r → Fin N) → ((g : P) → ((a : g.1) → Fin N)) := fun idx g a => idx a
  have hpart : ∀ j : Fin r, J.part j ∈ P := fun j => J.part_mem.2 (Finset.mem_univ j)
  have hself : ∀ j : Fin r, j ∈ J.part j := fun j => J.mem_part_self.2 (Finset.mem_univ j)
  have hbij : Function.Bijective res := by
    constructor
    · intro idx idx' h
      funext j
      have := congrFun (congrFun h ⟨J.part j, hpart j⟩) ⟨j, hself j⟩
      exact this
    · intro B
      refine ⟨fun j => B ⟨J.part j, hpart j⟩ ⟨j, hself j⟩, ?_⟩
      funext g a
      exact dep_congr B _ _ (Subtype.ext (J.part_eq_of_mem g.2 a.2)) _ _ rfl
  exact Fintype.sum_bijective res hbij _ _ fun idx => rfl

lemma enorm_finset_prod {ι : Type} (s : Finset ι) (f : ι → ℂ) :
    ‖∏ i ∈ s, f i‖ₑ = ∏ i ∈ s, ‖f i‖ₑ := by
  simp only [enorm_eq_nnnorm, nnnorm_prod, ENNReal.ofNNReal_finsetProd]

end VSPSqrt.Cor72Aux

open VSPSqrt VSPSqrt.Cor72Aux in
theorem solution (N : ℕ) (φ : Vec N → ℝ) (σ : ℝ) (hσ : 0 ≤ σ)
    (hφ : IsBulkDensity N φ σ) (r : ℕ) (hr : 1 ≤ r)
    (J : Finpartition (Finset.univ : Finset (Fin r))) :
    partNorm (wick N r φ : Tensor ℂ r (fun _ => N)) J.parts ≤
      Rconst ^ r * (r : ℝ) ^ ((J.parts.card : ℝ) / 2) *
        (σ + 2 * (r : ℝ) ^ 2 + r) ^ (((r : ℝ) - J.parts.card) / 2) := by
  classical
  set P := J.parts with hP
  set X : ℝ := σ + 2 * (r : ℝ) ^ 2 + r with hX
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hXpos : 0 < X := by positivity
  have hR : 0 ≤ Rconst := by unfold Rconst B1; norm_num
  set Bd : ℝ := Rconst ^ r * (r : ℝ) ^ ((P.card : ℝ) / 2) * X ^ (((r : ℝ) - P.card) / 2)
    with hBd
  have hBd0 : 0 ≤ Bd := by positivity
  set μ := bulkPair N φ with hμ
  have h71 := proposition_7_1 N φ σ hσ hφ
  -- the monomials are integrable
  have hint : ∀ idx : Fin r → Fin N, Integrable (mono idx) μ := by
    intro idx
    have hx : ∑ i, ‖(Pi.single idx (1 : ℂ) : (Fin r → Fin N) → ℂ) i‖ ^ 2 ≤ 1 := by
      rw [Finset.sum_eq_single idx (fun b _ hb => by simp [hb]) (by simp)]
      simp
    have h := (le_iSup₂ (f := fun (x : (Fin r → Fin N) → ℂ) (_ : ∑ idx, ‖x idx‖ ^ 2 ≤ 1) =>
      eLpNorm (fun q : Vec N × Vec N => cTensorEval x q.1 q.2) (ENNReal.ofReal 1) μ) _ hx).trans
        (h71.2 r hr)
    rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_enorm] at h
    have heq : ∀ q : Vec N × Vec N,
        cTensorEval (Pi.single idx (1 : ℂ) : (Fin r → Fin N) → ℂ) q.1 q.2 = mono idx q := by
      intro q
      unfold cTensorEval
      rw [Finset.sum_eq_single idx (fun b _ hb => by simp [hb]) (by simp)]
      simp [mono, w]
    simp only [heq] at h
    exact ⟨(continuous_mono idx).aestronglyMeasurable, lt_of_le_of_lt h ENNReal.ofReal_lt_top⟩
  -- block facts
  have hcard_pos : ∀ g ∈ P, 1 ≤ g.card := fun g hg =>
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (J.ne_bot hg))
  have hcard_le : ∀ g ∈ P, g.card ≤ r := fun g _ => by
    simpa using Finset.card_le_univ g
  have hsum_card : ∑ g ∈ P, g.card = r := by
    rw [hP, J.sum_card_parts]; simp
  -- the bound for each admissible `y`
  have hmain : ∀ y : (g : Finset (Fin r)) → ((a : g) → Fin N) → ℂ,
      (∀ g ∈ P, ∑ i, ‖y g i‖ ^ 2 ≤ 1) →
      ‖∑ idx, wick N r φ idx * ∏ g ∈ P, y g (fun a => idx a)‖ ≤ Bd := by
    intro y hy
    -- pairing as an integral
    have hpair : ∑ idx, wick N r φ idx * ∏ g ∈ P, y g (fun a => idx a) =
        ∫ q, ∏ g ∈ P, blockEval g (y g) q ∂μ := by
      have hfun : (fun q => ∏ g ∈ P, blockEval g (y g) q) =
          fun q => ∑ idx : Fin r → Fin N, (∏ g ∈ P, y g (fun a => idx a)) * mono idx q := by
        funext q; exact (key_identity J y q).symm
      rw [hfun, integral_finsetSum _ fun idx _ => (hint idx).const_mul _]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [integral_const_mul, mul_comm]; rfl
    -- exponents
    set p : Finset (Fin r) → ℝ := fun g => (g.card : ℝ) / r with hp
    have hp_sum : ∑ g ∈ P, p g = 1 := by
      rw [hp, ← Finset.sum_div, div_eq_one_iff_eq (by positivity)]
      exact_mod_cast hsum_card
    have hp_nonneg : ∀ g ∈ P, 0 ≤ p g := fun g _ => by positivity
    have hcpos : ∀ g ∈ P, (0 : ℝ) < g.card := fun g hg => by
      exact_mod_cast hcard_pos g hg
    -- Hölder
    have hHolder : ∫⁻ q, ∏ g ∈ P, ‖blockEval g (y g) q‖ₑ ∂μ ≤
        ∏ g ∈ P, eLpNorm (blockEval g (y g)) (ENNReal.ofReal ((r : ℝ) / g.card)) μ := by
      have h := ENNReal.lintegral_prod_norm_pow_le (μ := μ) P
        (f := fun g q => ‖blockEval g (y g) q‖ₑ ^ ((r : ℝ) / g.card))
        (fun g _ => ((continuous_blockEval g (y g)).measurable.enorm.pow_const _).aemeasurable)
        hp_sum hp_nonneg
      have hpow : ∀ g ∈ P, ∀ q, (‖blockEval g (y g) q‖ₑ ^ ((r : ℝ) / g.card)) ^ p g =
          ‖blockEval g (y g) q‖ₑ := by
        intro g hg q
        have hc := (hcpos g hg).ne'
        have hr0 : (r : ℝ) ≠ 0 := by positivity
        rw [← ENNReal.rpow_mul, hp]; simp only
        rw [show (r : ℝ) / g.card * (g.card / r) = 1 by field_simp, ENNReal.rpow_one]
      have hlhs : (fun q => ∏ g ∈ P, (‖blockEval g (y g) q‖ₑ ^ ((r : ℝ) / g.card)) ^ p g) =
          fun q => ∏ g ∈ P, ‖blockEval g (y g) q‖ₑ := by
        funext q; exact Finset.prod_congr rfl fun g hg => hpow g hg q
      rw [hlhs] at h
      refine h.trans (le_of_eq (Finset.prod_congr rfl fun g hg => ?_))
      have hpos : (0 : ℝ) < (r : ℝ) / g.card := by have := hcpos g hg; positivity
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hpos) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hpos.le, hp]
      simp only
      congr 1
      rw [one_div, inv_div]
    -- bound on each block
    have hblock : ∀ g ∈ P,
        eLpNorm (blockEval g (y g)) (ENNReal.ofReal ((r : ℝ) / g.card)) μ ≤
          ENNReal.ofReal (Rconst ^ g.card * ((r : ℝ) / g.card) ^ ((1 : ℝ) / 2) *
            X ^ (((g.card : ℝ) - 1) / 2)) := by
      intro g hg
      have hθ := h71.1 r hr' g.card (hcard_pos g hg) (by exact_mod_cast hcard_le g hg)
      have hx : ∑ i, ‖reindex g (y g) i‖ ^ 2 ≤ 1 := by rw [reindex_norm]; exact hy g hg
      have hle := (le_iSup₂ (f := fun (x : (Fin g.card → Fin N) → ℂ)
        (_ : ∑ idx, ‖x idx‖ ^ 2 ≤ 1) =>
        eLpNorm (fun q : Vec N × Vec N => cTensorEval x q.1 q.2)
          (ENNReal.ofReal ((r : ℝ) / g.card)) μ) _ hx).trans hθ
      have hfe : blockEval g (y g) = fun q : Vec N × Vec N => cTensorEval (reindex g (y g)) q.1 q.2 := by
        funext q; exact blockEval_eq g (y g) q
      rw [hfe]; exact hle
    -- combine the blocks
    have hprod : ∏ g ∈ P, ENNReal.ofReal (Rconst ^ g.card * ((r : ℝ) / g.card) ^ ((1 : ℝ) / 2) *
        X ^ (((g.card : ℝ) - 1) / 2)) ≤ ENNReal.ofReal Bd := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun g _ => by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_card,
        ← Real.rpow_sum_of_pos hXpos]
      have hexpo : ∑ g ∈ P, (((g.card : ℝ) - 1) / 2) = ((r : ℝ) - P.card) / 2 := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [← Nat.cast_sum, hsum_card]
      rw [hexpo, hBd]
      gcongr
      calc ∏ g ∈ P, ((r : ℝ) / g.card) ^ ((1 : ℝ) / 2)
          ≤ ∏ _g ∈ P, (r : ℝ) ^ ((1 : ℝ) / 2) := by
            refine Finset.prod_le_prod (fun g _ => by positivity) fun g hg => ?_
            apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
            exact div_le_self (by positivity) (by exact_mod_cast hcard_pos g hg)
        _ = (r : ℝ) ^ ((P.card : ℝ) / 2) := by
            rw [Finset.prod_const, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            ring_nf
    have htot : ‖∫ q, ∏ g ∈ P, blockEval g (y g) q ∂μ‖ₑ ≤ ENNReal.ofReal Bd := by
      refine (enorm_integral_le_lintegral_enorm (μ := μ)
        (fun q : Vec N × Vec N => ∏ g ∈ P, blockEval g (y g) q)).trans ?_
      simp only [enorm_finset_prod]
      exact hHolder.trans ((Finset.prod_le_prod' fun g hg => hblock g hg).trans hprod)
    rw [hpair]
    rw [← ofReal_norm] at htot
    exact (ENNReal.ofReal_le_ofReal_iff hBd0).mp htot
  -- the supremum
  unfold partNorm
  refine Real.sSup_le ?_ hBd0
  rintro t ⟨y, hy, rfl⟩
  exact hmain y hy
