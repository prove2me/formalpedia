-- Prove2me | solution 1 for GlobalTheory.T.rankOne_reduction_frobeniusPullback_eq_shift
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:06:43.884128+00:00
-- url     : https://prove2.me/submissions/40e495be-cd55-4a58-a7b7-1ec051bf355a

import Mathlib
import Definitions.hex_2c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankOneReductionFrobeniusPullbackEqShift
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_2b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankOneReductionFrobeniusPullbackEqShiftStatement
import Definitions.hex_b6.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsPresOfRealD
import Theorems.hex_da.hex_a2.Thm_GlobalTheory_PhiGam_vv_ne_zero
import Theorems.hex_d2.hex_04.Thm_GlobalTheory_RankOneReduction_eq_unit_mul_pow
import Theorems.hex_7a.hex_7f.Thm_GlobalTheory_RankOneReduction_exists_gen
import Theorems.hex_29.hex_5a.Thm_GlobalTheory_RankOneReduction_j_rel
import Theorems.hex_4d.hex_ae.Thm_GlobalTheory_RankOneReduction_pull_span
import Theorems.hex_43.hex_85.Thm_GlobalTheory_RankOneReduction_rank_one
import Theorems.hex_72.hex_6d.Thm_GlobalTheory_RankOneReduction_red_Q
import Theorems.hex_e9.hex_ab.Thm_GlobalTheory_RankOneReduction_sh_span
import Theorems.hex_4c.hex_fe.Thm_GlobalTheory_RankOneReduction_span_unit_pow
import Theorems.hex_a2.hex_0d.Thm_GlobalTheory_RedAct_gamma_action_reduction
import Theorems.hex_1c.hex_f1.Thm_P2M_GlobalTheory_Present_Pres_j____301fe63d1db3
import Theorems.hex_56.hex_48.Thm_P2M_GlobalTheory_RankOneReduction__D_smulA_9e5ed503fcaf
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace GlobalTheory.RankOneReduction
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
section Wach
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n₀ : ℕ}
    {W : LocWach PD LL O v n₀} {k : Type} [Field k] [Algebra O k]
variable {l n : ℕ} {R : RingPG k l} {F : DFun R n G} {ι : k⸨X⸩ →ₐ[k] k⸨X⸩} {τ : ZMod n → ZMod n₀} {γ : W.Gam}
theorem main_gen [Fact l.Prime] [CharP k l] (hp : PD.p = l) (hs : W.s = 1) (p : Pres W F ι τ γ)
    (h1 : ∃ u : (k⟦X⟧)ˣ, ι (vv k) = ((u : k⟦X⟧) : k⸨X⸩) * vv k ^ (l - 1))
    (h2 : ∀ a : k⟦X⟧, ∃ b : k⟦X⟧, ι (a : k⸨X⸩) = (b : k⸨X⸩))
    (hΔ : ∀ a : O⟦X⟧, (∀ δ ∈ W.DelF, W.γ₀ δ a = a) →
      ∃ c : k⟦X⟧, ι (c : k⸨X⸩) = ((PowerSeries.map (algebraMap O k) a : k⟦X⟧) : k⸨X⸩))
    {T A q} (h : Onto T A q) (b : ↥(DΔ W T)) (hb : ∀ c : LetA O n₀, c • (b : W.DD T) = 0 → c = 0)
    (hN : W.N T = Submodule.span (LetA O n₀) {(b : W.DD T)}) (N : Lats k n A.m)
    (hNi : ∀ i y, y ∈ N i ↔ ∃ x : ↥(DΔ W T), (x : W.DD T) ∈ W.N T ∧ p.j T A q i x = y) (i : ZMod n) (a : ℤ)
    (hr1 : ∀ x ∈ W.φpull T, ∃ y ∈ W.N T,
      W.Q ^ (-a).toNat • (letE (τ i) : LetA O n₀) • x = W.Q ^ a.toNat • (letE (τ i) : LetA O n₀) • y)
    (hr2 : ∀ y ∈ W.N T, ∃ x ∈ W.φpull T,
      W.Q ^ (-a).toNat • (letE (τ i) : LetA O n₀) • x = W.Q ^ a.toNat • (letE (τ i) : LetA O n₀) • y) :
    pull ((F.D A).φ i) (N (i - 1)) = sh a (N i) := by
  have hd : 0 < l - 1 := Nat.sub_pos_of_lt (Fact.out : l.Prime).one_lt
  have hbN : (b : W.DD T) ∈ W.N T := by rw [hN]; exact Submodule.mem_span_singleton_self _
  have htf : ∀ (j : ZMod n₀) (c : LetA O n₀), c • (letE j : LetA O n₀) • (b : W.DD T) = 0 → c j = 0 := by
    intro j c hc
    rw [smul_smul] at hc
    simpa [letE] using congrFun (hb _ hc) j
  have hspan : ∀ i, N i = Submodule.span k⟦X⟧ {p.j T A q i b} := by
    intro i
    apply le_antisymm
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := (hNi i y).mp hy
      rw [hN] at hx
      obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hx
      obtain ⟨c, -, hc⟩ := j_rel p hΔ h i b x g (by rw [← hg, smul_comm]) (htf _)
      exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩
    · rw [Submodule.span_singleton_le_iff_mem, hNi]
      exact ⟨b, hbN, rfl⟩
  let fb : ↥(DΔ W T) := ⟨W.φD T b, φ_mem W T b⟩
  have hfb : p.j T A q i fb = (F.D A).φ i (p.j T A q (i - 1) b) := p.j_φ' h i b
  rw [hspan, hspan, pull_span R _ ((F.D A).φ_semi i), sh_span, ← hfb]
  have hpull : ∀ x ∈ W.φpull T, ∃ d : LetA O n₀, d • (fb : W.DD T) = x := by
    intro x hx
    rw [← Submodule.mem_span_singleton]
    refine (Submodule.span_le.mpr ?_ : W.φpull T ≤ _) hx
    rintro _ ⟨y, hy, rfl⟩
    rw [hN] at hy
    obtain ⟨g, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact Submodule.mem_span_singleton.mpr ⟨W.φA g, (φD_smulA T g _).symm⟩
  obtain ⟨y, hy, hc⟩ := hr1 (fb : W.DD T) (Submodule.subset_span ⟨b, hbN, rfl⟩)
  rw [hN] at hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨x, hx, hd'⟩ := hr2 _ hbN
  obtain ⟨d, rfl⟩ := hpull x hx
  set e : LetA O n₀ := letE (τ i) with he
  have hQ := red_Q (W := W) (k := k) hp hs (τ i)
  have hcd : PowerSeries.map (algebraMap O k) (c (τ i)) * PowerSeries.map (algebraMap O k) (d (τ i)) = 1 := by
    have h3 : (W.Q ^ a.toNat * (c * d) - W.Q ^ a.toNat) • e • (b : W.DD T) = 0 := by
      rw [sub_smul, ← hd', sub_eq_zero]
      calc (W.Q ^ a.toNat * (c * d)) • e • (b : W.DD T) = d • W.Q ^ a.toNat • e • c • (b : W.DD T) := by
            simp only [smul_smul]; congr 1; ring
        _ = d • W.Q ^ (-a).toNat • e • (fb : W.DD T) := by rw [hc]
        _ = _ := by simp only [smul_smul]; congr 1; ring
    have h4 := congrArg (PowerSeries.map (algebraMap O k)) (htf _ _ h3)
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, map_sub, map_mul, map_pow, map_zero, hQ] at h4
    apply mul_left_cancel₀ (pow_ne_zero a.toNat (pow_ne_zero (l - 1) (PowerSeries.X_ne_zero (R := k))))
    rw [mul_one]
    exact sub_eq_zero.mp h4
  rcases le_total 0 a with ha | ha
  · have h0 : (-a).toNat = 0 := by omega
    rw [h0, pow_zero, one_smul] at hc
    obtain ⟨c', hc', hj⟩ := j_rel p hΔ h i b fb (W.Q ^ a.toNat * c)
      (by rw [hc]; simp only [smul_smul]; congr 1; ring) (htf _)
    rw [Pi.mul_apply, Pi.pow_apply, map_mul, map_pow, hQ] at hc'
    obtain ⟨u, hu⟩ := eq_unit_mul_pow ι hd h1 h2 c' _ (IsUnit.of_mul_eq_one _ hcd) _ hc'
    rw [hj, hu, span_unit_pow, Int.toNat_of_nonneg ha]
  · have h0 : a.toNat = 0 := by omega
    rw [h0, pow_zero, one_smul] at hd'
    obtain ⟨c', hc', hj⟩ := j_rel p hΔ h i fb b (W.Q ^ (-a).toNat * d)
      (by rw [← hd']; simp only [smul_smul]; congr 1; ring)
      (fun z hz => htf _ z (by
        rw [← hd']
        calc z • W.Q ^ (-a).toNat • e • d • (fb : W.DD T) = (W.Q ^ (-a).toNat * d) • z • e • (fb : W.DD T) := by
              simp only [smul_smul]; congr 1; ring
          _ = 0 := by rw [hz, smul_zero]))
    rw [Pi.mul_apply, Pi.pow_apply, map_mul, map_pow, hQ] at hc'
    obtain ⟨u, hu⟩ := eq_unit_mul_pow ι hd h1 h2 c' _ (IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hcd)) _ hc'
    rw [← sh_span, hj, hu, span_unit_pow, sh_span, smul_smul, ← zpow_add₀ (vv_ne_zero k),
      Int.toNat_of_nonneg (by omega), add_neg_cancel, zpow_zero, one_smul]
end Wach
end GlobalTheory.RankOneReduction
end
end
section
noncomputable section
namespace GlobalTheory.RankOneReduction
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
section Wach
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n₀ : ℕ}
    {W : LocWach PD LL O v n₀} {k : Type} [Field k] [Algebra O k]
variable {l n : ℕ} {R : RingPG k l} {F : DFun R n G} {ι : k⸨X⸩ →ₐ[k] k⸨X⸩} {τ : ZMod n → ZMod n₀} {γ : W.Gam}
theorem main_QN [Fact l.Prime] [CharP k l] (hp : PD.p = l) (hs : W.s = 1) (p : Pres W F ι τ γ)
    (hcyc : GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters.IsCyclotomic R ι)
    (e : {δ // δ ∈ W.DelF} ≃ {z : ℤ_[l] // z ^ (l - 1) = 1})
    (he : ∀ δ a, PowerSeries.map (algebraMap O k) (W.γ₀ δ.1 a) =
      GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters.deltaPi k l (e δ).1 (PowerSeries.map (algebraMap O k) a))
    {lam : O} (hsurj : Function.Surjective (algebraMap O k)) (hk : ∀ x, algebraMap O k x = 0 ↔ lam ∣ x)
    {emb : ZMod n → (K₀ →ₐ[Qp] LL)} (hbij : Function.Bijective emb) (hτ : ∀ i, W.emb (τ i) = emb i)
    (hQN : GlobalTheory.WachUse.QN W) (T : LocLat G Qp LL O) (A : Ob k G) (q : ↥T.L.T →ₗ[O] (Fin A.m → k))
    (U : ZMod n → Multiset ℤ) (hon : Onto T A q) (hker : KerIs lam q) (hcr : CrysWith PD emb T.ρ U)
    (N : Lats k n A.m)
    (hN : ∀ i y, y ∈ N i ↔ ∃ x : ↥(DΔ W T), (x : W.DD T) ∈ W.N T ∧ p.j T A q i x = y) (a : ZMod n → ℤ)
    (hm : A.m = 1) (hU : ∀ i, U i = {a i}) (i : ZMod n) :
    pull ((F.D A).φ i) (N (i - 1)) = sh (a i) (N i) := by
  have hΔ : ∀ b : O⟦X⟧, (∀ δ ∈ W.DelF, W.γ₀ δ b = b) →
      ∃ c : k⟦X⟧, ι (c : k⸨X⸩) = ((PowerSeries.map (algebraMap O k) b : k⟦X⟧) : k⸨X⸩) := by
    intro b hb
    refine (hcyc.2.2.1 _).mp fun z hz => ?_
    obtain ⟨δ, hδ⟩ := e.surjective ⟨z, hz⟩
    have h := he δ b
    rw [hδ, hb δ.1 δ.2] at h
    exact h.symm
  obtain ⟨h1, h2⟩ := rank_one hsurj hk T hm q hon.1 hker
  obtain ⟨b, hb, hNb⟩ := exists_gen hQN.1 T hcr.1 h1
  choose σ hσ using fun j => hbij.2 (W.emb j)
  have hστ : σ (τ i) = i := hbij.1 ((hσ _).trans (hτ i))
  have hcr' : CrysWith PD W.emb T.ρ (fun j => {a (σ j)}) :=
    ⟨hcr.1, fun j => by have h := hcr.2 (σ j); rw [hσ j, hU] at h; exact h⟩
  have hr := hQN.2.2.1 T (fun j => a (σ j)) hcr' h2 (τ i)
  have h := main_gen hp hs p hcyc.1 hcyc.2.1 hΔ hon b hb hNb N hN i (a (σ (τ i))) hr.1 hr.2
  rwa [hστ] at h
end Wach
end GlobalTheory.RankOneReduction
end
end
section
noncomputable section
namespace GlobalTheory.RankOneReduction
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
theorem pull_eq_sh : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (H : LocHW l P) (S : TopSit P) (k : Type) [Field k] [Algebra S.O k] [CharP k l], S.IsRes k → ∀ {R : RingPG k l} (ι : k⸨X⸩ →ₐ[k] k⸨X⸩) (F : DFun R S.n S.G) (τ : ZMod S.n → ZMod (Module.finrank ℚ_[l] ↥(K0 S.K))) (γ : (S.W H).Gam) (p : Pres (S.W H) F ι τ γ), GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters.IsCyclotomic R ι → (∀ i, (S.W H).emb (τ i) = S.emb i) → ((S.W H).χΓ γ : S.O) = 1 + (l : S.O) → GlobalTheory.WachUse.QN (S.W H) → ∀ (T : LocLat S.G ℚ_[l] ↥S.LL.1 S.O) (A : Ob k S.G) q (U : ZMod S.n → Multiset ℤ), Onto T A q → KerIs S.Γ.lam q → CrysWith (P.PD S.K) S.emb T.ρ U → ∀ N : Lats k S.n A.m, (∀ i y, y ∈ N i ↔ ∃ x : ↥(DΔ (S.W H) T), (x : (S.W H).DD T) ∈ (S.W H).N T ∧ p.j T A q i x = y) → ∀ a : ZMod S.n → ℤ, A.m = 1 → (∀ i, U i = {a i}) → ∀ i, pull ((F.D A).φ i) (N (i - 1)) = sh (a i) (N i) := by
  intro l _ P H S k _ _ _ hres R ι F τ γ p hcyc hτ _ hQN T A q U hon hker hcr N hN a hm hU i
  obtain ⟨-, e, he⟩ := GlobalTheory.RedAct.gamma_action_reduction H S k
  have hs : (S.W H).s = 1 := H.W_s S.K 1 S.LL _
  exact main_QN (W := S.W H) (P.PD_p S.K) hs p hcyc e he hres.1 hres.2 S.hyp.1.2.2.2.1 hτ hQN T A q U hon hker hcr
    N hN a hm hU i
end GlobalTheory.RankOneReduction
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
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
set_option maxHeartbeats 1000000
theorem solution : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (H : LocHW l P) (S : TopSit P) (k : Type) [Field k] [Algebra S.O k] [CharP k l], S.IsRes k → ∀ {R : RingPG k l} (ι : k⸨X⸩ →ₐ[k] k⸨X⸩) (F : DFun R S.n S.G) (τ : ZMod S.n → ZMod (Module.finrank ℚ_[l] ↥(K0 S.K))) (γ : (S.W H).Gam) (p : Pres (S.W H) F ι τ γ), GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters.IsCyclotomic R ι → (∀ i, (S.W H).emb (τ i) = S.emb i) → ((S.W H).χΓ γ : S.O) = 1 + (l : S.O) → GlobalTheory.WachUse.QN (S.W H) → ∀ (T : LocLat S.G ℚ_[l] ↥S.LL.1 S.O) (A : Ob k S.G) q (U : ZMod S.n → Multiset ℤ), Onto T A q → KerIs S.Γ.lam q → CrysWith (P.PD S.K) S.emb T.ρ U → ∀ N : Lats k S.n A.m, (∀ i y, y ∈ N i ↔ ∃ x : ↥(DΔ (S.W H) T), (x : (S.W H).DD T) ∈ (S.W H).N T ∧ p.j T A q i x = y) → ∀ a : ZMod S.n → ℤ, A.m = 1 → (∀ i, U i = {a i}) → ∀ i, pull ((F.D A).φ i) (N (i - 1)) = sh (a i) (N i) := by
  first | exact @GlobalTheory.RankOneReduction.pull_eq_sh | exact GlobalTheory.RankOneReduction.pull_eq_sh | (intros; apply GlobalTheory.RankOneReduction.pull_eq_sh <;> assumption)
