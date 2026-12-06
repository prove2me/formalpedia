-- Prove2me | solution 2 for GlobalTheory.RankOneReduction.main_QN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:00:27.580106+00:00
-- url     : https://prove2.me/submissions/8d424b29-8d7f-4875-bf70-603011456a3f

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_b6.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsPresOfRealD
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_31.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReduction
import Definitions.hex_2c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankOneReductionFrobeniusPullbackEqShift
import Theorems.hex_64.hex_96.Thm_GlobalTheory_RankOneReduction_main_gen
import Theorems.hex_43.hex_85.Thm_GlobalTheory_RankOneReduction_rank_one
import Theorems.hex_7a.hex_7f.Thm_GlobalTheory_RankOneReduction_exists_gen
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen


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
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n₀ : ℕ}
    {W : LocWach PD LL O v n₀} {k : Type} [Field k] [Algebra O k]
variable {l n : ℕ} {R : RingPG k l} {F : DFun R n G} {ι : k⸨X⸩ →ₐ[k] k⸨X⸩} {τ : ZMod n → ZMod n₀} {γ : W.Gam}
namespace GlobalTheory.RankOneReduction
theorem _root_.solution [Fact l.Prime] [CharP k l] (hp : PD.p = l) (hs : W.s = 1) (p : Pres W F ι τ γ)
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
end GlobalTheory.RankOneReduction
