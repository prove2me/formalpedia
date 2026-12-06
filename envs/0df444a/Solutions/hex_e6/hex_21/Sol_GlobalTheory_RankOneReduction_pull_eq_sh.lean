-- Prove2me | solution 1 for GlobalTheory.RankOneReduction.pull_eq_sh
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:59:02.497878+00:00
-- url     : https://prove2.me/submissions/0b8f6d3d-4f26-44af-94a5-f2035557b8b3

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_b6.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsPresOfRealD
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_31.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReduction
import Definitions.hex_2c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankOneReductionFrobeniusPullbackEqShift
import Theorems.hex_7a.hex_7f.Thm_GlobalTheory_RankOneReduction_exists_gen
import Theorems.hex_64.hex_96.Thm_GlobalTheory_RankOneReduction_main_gen
import Theorems.hex_43.hex_85.Thm_GlobalTheory_RankOneReduction_rank_one
import Theorems.hex_a2.hex_0d.Thm_GlobalTheory_RedAct_gamma_action_reduction
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RankOneReduction
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
theorem solution : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (H : LocHW l P) (S : TopSit P) (k : Type) [Field k] [Algebra S.O k] [CharP k l], S.IsRes k → ∀ {R : RingPG k l} (ι : k⸨X⸩ →ₐ[k] k⸨X⸩) (F : DFun R S.n S.G) (τ : ZMod S.n → ZMod (Module.finrank ℚ_[l] ↥(K0 S.K))) (γ : (S.W H).Gam) (p : Pres (S.W H) F ι τ γ), GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters.IsCyclotomic R ι → (∀ i, (S.W H).emb (τ i) = S.emb i) → ((S.W H).χΓ γ : S.O) = 1 + (l : S.O) → GlobalTheory.WachUse.QN (S.W H) → ∀ (T : LocLat S.G ℚ_[l] ↥S.LL.1 S.O) (A : Ob k S.G) q (U : ZMod S.n → Multiset ℤ), Onto T A q → KerIs S.Γ.lam q → CrysWith (P.PD S.K) S.emb T.ρ U → ∀ N : Lats k S.n A.m, (∀ i y, y ∈ N i ↔ ∃ x : ↥(DΔ (S.W H) T), (x : (S.W H).DD T) ∈ (S.W H).N T ∧ p.j T A q i x = y) → ∀ a : ZMod S.n → ℤ, A.m = 1 → (∀ i, U i = {a i}) → ∀ i, pull ((F.D A).φ i) (N (i - 1)) = sh (a i) (N i) := by
  intro l _ P H S k _ _ _ hres R ι F τ γ p hcyc hτ _ hQN T A q U hon hker hcr N hN a hm hU i
  obtain ⟨-, e, he⟩ := GlobalTheory.RedAct.gamma_action_reduction H S k
  have hs : (S.W H).s = 1 := H.W_s S.K 1 S.LL _
  exact main_QN (W := S.W H) (P.PD_p S.K) hs p hcyc e he hres.1 hres.2 S.hyp.1.2.2.2.1 hτ hQN T A q U hon hker hcr
    N hN a hm hU i
