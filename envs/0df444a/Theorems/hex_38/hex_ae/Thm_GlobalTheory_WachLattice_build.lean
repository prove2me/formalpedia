-- Prove2me | Theorems.hex_38.hex_ae.Thm_GlobalTheory_WachLattice_build
-- name    : GlobalTheory.WachLattice.build
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:41:58.870491+00:00
-- url     : https://prove2.me/theorems/38aeabb0-619b-55d9-801c-24ecbf559dd9
-- title:
--   Wach Lattice: build
-- statement:
--   The Wach Lattice construction uses the build property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitOfOneTmul.lean#L56-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitOfOneTmul.lean#L56-L218

import Mathlib
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_91.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInterStatement
import Definitions.hex_7e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWittTiltLatticeTensorCancelStatement
import Definitions.hex_c3.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittTwistInvariantBasisChangeStatement
import Definitions.hex_f3.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachPrismOverIntegersStatement
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysLatOfTrivial
import Definitions.hex_2e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismaticFCrystalValueLocalPrismAinfWittTensorStatement
import Definitions.hex_26.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdicCoordinatesOfBasisModPStatement
import Definitions.hex_4c.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBaseChangeLatticeOfBasisAfterExtensionStatement
import Definitions.hex_33.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsUnitMatrixOfPowSmulSpanInvertStatement
import Definitions.hex_6b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProjectiveOfFreeLatticeOverFiniteFreeRingStatement
import Definitions.hex_5e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitOfOneTmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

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
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n s : ℕ}
    {Γ : WGam PD LL O v n s} {R : WSer Γ}
    {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
    {I : WIo R RA RW inclR φR gR πA}
set_option maxHeartbeats 1000000

theorem GlobalTheory.WachLattice.build (E : WEt I) [Nontrivial R.EE] {Zl S W : Type} [CommRing Zl] [CommRing S] [CommRing W]
    (a : S →+* LetA O n) (z : PowerSeries Zl →+* S) (c : W →+* RW) (ψ : S →+* W) (π Q : S)
    (hψ : ∀ s, I.ioE (algebraMap _ R.EE (a s)) = c (ψ s)) (ha : Function.Injective a)
    (hinj : Function.Injective I.ioE) (hunit : ∀ x : R.EE, IsUnit (I.ioE x) → IsUnit x)
    (hπ : a π = letπ) (hQ : a Q = R.Q)
    (hz : ∃ (d : ℕ) (w : Fin d → S), ∀ y : S, ∃! c : Fin d → PowerSeries Zl, y = ∑ i, z (c i) * w i)
    (d : ℕ) (o : Fin d → O) (hA : ∀ α : LetA O n, ∃ s : Fin d → S, α = ∑ j, o j • a (s j))
    (hE : ∀ e : R.EE, ∃ e' : Fin d → R.EE, (∀ j, I.ioE (e' j) ∈ Set.range c) ∧ e = ∑ j, o j • e' j)
    (L : ∀ T : LocLat G Qp LL O, Set (TW RW T))
    (hB : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → ∃ (q : ℕ) (x : Fin q → E.DD T),
      q = d * Module.finrank O ↥T.L.T ∧ (∀ y, ∃! w : Fin q → W, y = ∑ i, c (w i) • E.jD T (x i)) ∧
      ∀ y, y ∈ L T ↔ ∃ s : Fin q → S, y = ∑ i, c (ψ (s i)) • E.jD T (x i))
    (hφ : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → ∀ y ∈ L T, ∃ k : ℕ, c (ψ Q) ^ k • TWmap φR T y ∈ L T)
    (hφi : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → ∀ y ∈ L T, ∃ (k q : ℕ) (s : Fin q → S) (u : Fin q → TW RW T),
      (∀ i, u i ∈ L T) ∧ c (ψ Q) ^ k • y = ∑ i, c (ψ (s i)) • TWmap φR T (u i))
    (hΓ : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → ∀ (g : G), ∀ y ∈ L T, ∃ u ∈ L T,
      TWact (gR g) T g y - y = c (ψ π) • u)
    (hmap : ∀ (T T' : LocLat G Qp LL O) (f : LatHom T.L T'.L), IsCrys PD T.ρ → IsCrys PD T'.ρ → ∀ y ∈ L T,
      TensorProduct.map (LinearMap.id : RW →ₗ[O] RW) ((f.f.restrictScalars O).restrict f.T_le) y ∈ L T')
    (hone : IsCrys PD Γ.one.ρ) (e₀ : ↥Γ.one.L.T) (he₀ : Submodule.span O {e₀} = ⊤)
    (hLone : ∀ y, y ∈ L Γ.one ↔ ∃ α : LetA O n, y = I.ioE (algebraMap _ R.EE α) • ((1 : RW) ⊗ₜ[O] e₀)) :
    Nonempty (WN E (a.comp z)) := by sorry
