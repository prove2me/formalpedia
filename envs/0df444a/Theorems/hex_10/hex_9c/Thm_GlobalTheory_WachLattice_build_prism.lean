-- Prove2me | Theorems.hex_10.hex_9c.Thm_GlobalTheory_WachLattice_build_prism
-- name    : GlobalTheory.WachLattice.build_prism
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:55:40.792788+00:00
-- url     : https://prove2.me/theorems/109cab98-7eac-55b0-8369-378140b06cfb
-- title:
--   Wach Lattice: build prism
-- statement:
--   The Wach Lattice construction uses the build prism property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachLatticesExistAllLayersOfBhattScholze.lean#L26-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachLatticesExistAllLayersOfBhattScholze.lean#L26-L168

import Mathlib
import Definitions.hex_5e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitOfOneTmul
import Definitions.hex_4e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticesExistAllLayersOfBhattScholze
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Prism
open GlobalTheory GlobalTheory.WachLattice
variable {l : ℕ} [Fact l.Prime] {F : FinExt l} {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData ↥(GK F) Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n s : ℕ}
    {Γ : WGam PD LL O v n s} {R : WSer Γ}
    {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : ↥(GK F) → (RW →ₐ[O] RW)} {πA : RA}
    {I : WIo R RA RW inclR φR gR πA}
set_option maxHeartbeats 2000000

theorem GlobalTheory.WachLattice.build_prism (BS : GlobalTheory.Published.BhattScholzeCrystallineLattices) (E : WEt I) [Algebra ℤ_[l] O]
    [Nontrivial O] [FiniteDimensional Qp LL] (hO : Function.Injective (algebraMap O LL)) (hp : PD.p = l)
    {PS PW : Obj l ↥(OL F)} (ev : Hom PS PW) (ioH : Hom PS (ainfObj F)) (gH : ↥(GK F) → Hom PS PS)
    (a : PS.A →+* LetA O n) (z : PowerSeries ℤ_[l] →+* PS.A) (π Q : PS.A) (c : WCb l →+* RW)
    (hψ₀ : ∀ x, I.ioE (algebraMap _ R.EE (a x)) = c (inclW l (ainfId F (ioH.f x)))) (ha : Function.Injective a)
    (hinj : Function.Injective I.ioE) (hunit : ∀ x : R.EE, IsUnit (I.ioE x) → IsUnit x)
    (hγ : ∀ g x, a ((gH g).f x) = letγ (R.γ₀ (Γ.resΓ g)) (a x))
    (hio : ∀ g, ioH.comp (gH g) = (ainfHom F g).comp ioH) (hev : ∀ g, ev.comp (gH g) = ev)
    (hπ : a π = letπ) (hker : RingHom.ker ev.f = Ideal.span {π}) (hI : PS.I = Ideal.span {Q}) (hQ : a Q = R.Q)
    (hloc : IsLocalRing PS.A)
    (hz : ∃ (d : ℕ) (w : Fin d → PS.A), ∀ x, ∃! c : Fin d → PowerSeries ℤ_[l], x = ∑ i, z (c i) * w i)
    {d : ℕ} (o : Module.Basis (Fin d) ℤ_[l] O)
    (hA₀ : ∀ x : LetA O n, ∃! c : Fin d → PS.A, ∀ k, x k = ∑ i, PowerSeries.C (o i) * a (c i) k)
    (hRW : ∀ r : RW, ∃! w : Fin d → WCb l, r = ∑ j, o j • c (w j)) (hcu : ∀ w, IsUnit (c w) → IsUnit w)
    (hcφ : ∀ w, φR (c w) = c (frobW l w)) (hcg : ∀ (g : ↥(GK F)) w, gR g (c w) = c (galW l (g : GQ l) w))
    (hκ : ∀ T : LocLat ↥(GK F) Qp LL O,
      letI : Module ℤ_[l] ↥T.L.T := Module.compHom ↥T.L.T (algebraMap ℤ_[l] O)
      ∃ κ : (WCb l ⊗[ℤ_[l]] ↥T.L.T) ≃+ TW RW T, ∀ w t, κ (w ⊗ₜ[ℤ_[l]] t) = c w ⊗ₜ[O] t)
    (hreal : ∀ T : LocLat ↥(GK F) Qp LL O, IsCrys PD T.ρ →
      letI : Module ℤ_[l] ↥T.L.T := Module.compHom ↥T.L.T (algebraMap ℤ_[l] O)
      ∃ (ρ : ↥(GK F) → (↥T.L.T →ₗ[ℤ_[l]] ↥T.L.T)) (C : FCrys l ↥(OL F))
        (j : C.M (ainfObj F) →ₛₗ[(inclW l).comp (ainfId F).toRingHom] (WCb l ⊗[ℤ_[l]] ↥T.L.T)),
        Realises F C (ainfObj F) (ainfId F) ↥T.L.T ρ j ∧ ∀ g t, T.actT g t = ρ g t)
    (H : ↥(GK F) → Prop) (hH : ∀ g, H g → Γ.resΓ g = 1)
    (hmem : ∀ (T : LocLat ↥(GK F) Qp LL O) (q : ℕ) (x : Fin q → TW RW T) (A : Matrix (Fin q) (Fin q) R.EE),
      IsUnit A → (∀ g, H g → ∀ i, TWact (gR g) T g (x i) = x i) →
      (∀ j, TWmap φR T (x j) = ∑ i, TensorProduct.map (LinearMap.mulLeft O (I.ioE (A i j)))
        (LinearMap.id : ↥T.L.T →ₗ[O] ↥T.L.T) (x i)) → ∀ i, x i ∈ Set.range (E.jD T)) :
    Nonempty (WN E (a.comp z)) := by sorry
