-- Prove2me | Theorems.hex_07.hex_84.Thm_GlobalTheory_RedFun_exists_pres_tensor
-- name    : GlobalTheory.RedFun.exists_pres_tensor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:34:29.658134+00:00
-- url     : https://prove2.me/theorems/078407ba-5096-5a81-abdf-1068fc2c98e5
-- title:
--   Red Fun: exists pres tensor
-- statement:
--   The Red Fun construction uses the exists pres tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPresTensor.lean#L506-L545
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPresTensor.lean#L506-L545

import Mathlib
import Definitions.hex_a8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeOfSpan
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocalLatticeRepresentationSpace
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_f4.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomic
import Definitions.hex_31.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReduction
import Definitions.hex_02.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachModuleGeneratorReductionStatement
import Definitions.hex_05.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionCyclotomicEndoEqFrobeniusLaurentStatement
import Definitions.hex_dc.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDiagonalRingHomOfLetterwiseReductionsStatement
import Definitions.hex_1b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusFixedTensorEqConstantStatement
import Definitions.hex_7e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentWittTiltEqZeroOfResidueZeroStatement
import Definitions.hex_c7.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KernelInverseFibreProductLatticesStatement
import Definitions.hex_22.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeQuotientsClosedSubQuotSumStatement
import Definitions.hex_39.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedOfFixedByDeltaGammaLiftsStatement
import Definitions.hex_21.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerRootsActFaithfullyLaurentStatement
import Definitions.hex_87.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLetterBijectionStatement
import Definitions.hex_ef.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionMapPi0Statement
import Definitions.hex_c3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankAndKernelOfLetterImageTensorStatement
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExactFunctorPhiGammaOfFramesStatement
import Definitions.hex_c2.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrameOfTorsionInvariantsStatement
import Definitions.hex_61.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPresTensor
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RedFun
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions TensorProduct
open scoped LaurentSeries PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n} {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
    (E : EtTie W RA RW inclR φR gR πA) {k : Type} [Field k] [Algebra O k]
    {Rk : Type} [CommRing Rk] [Algebra k Rk] [Algebra O Rk] [IsScalarTower O k Rk] (ρ : RW →ₐ[O] Rk)
variable {E ρ}
omit [Algebra k Rk] [Algebra O Rk] [IsScalarTower O k Rk]

theorem GlobalTheory.RedFun.exists_pres_tensor (E : EtTie W RA RW inclR φR gR πA) [IsDomain O] [IsPrincipalIdealRing O]
    (hO : Function.Injective (algebraMap O LL))
    (hm : ∀ m : Ideal W.EE, m.IsMaximal → m.map E.ioE.toRingHom ≠ ⊤)
    (l : ℕ) [Fact l.Prime] [CharP k l] (hp : PD.p = l) (lam : O) (h1 : Function.Surjective (algebraMap O k))
    (h2 : ∀ x, algebraMap O k x = 0 ↔ lam ∣ x) (h3 : lam ≠ 0)
    (hidem : ∀ x : RW, IsIdempotentElem x → ((1 : k) ⊗ₜ[O] x : k ⊗[O] RW) = 0 → x = 0)
    (amul : ∀ g h x, gR (g * h) x = gR g (gR h x)) (aone : gR 1 = AlgHom.id O RW)
    (hcomm : ∀ g x, φR (gR g x) = gR g (φR x))
    (hfix : ∀ x : k ⊗[O] RW, Algebra.TensorProduct.map (AlgHom.id k k) φR x = x →
      ∃ c : k, x = algebraMap k (k ⊗[O] RW) c)
    (R : RingPG k l) (ι : k⸨X⸩ →ₐ[k] k⸨X⸩) (hι : GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters.IsCyclotomic R ι)
    (hv : ι (vv k) = ((1 + ∑ᶠ z : {z : ℤ_[l] // z ^ (l - 1) = 1},
      GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters.onePlusPow k l z.1 : k⟦X⟧) : k⸨X⸩))
    (e : {δ // δ ∈ W.DelF} ≃ {z : ℤ_[l] // z ^ (l - 1) = 1})
    (he : ∀ δ b, PowerSeries.map (algebraMap O k) (W.γ₀ δ.1 b) =
      GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters.deltaPi k l (e δ).1 (PowerSeries.map (algebraMap O k) b))
    (hc : ((W.DelF.card : ℕ) : k) ≠ 0) (γ : W.Gam)
    (hγ : ∀ b, PowerSeries.map (algebraMap O k) (W.γ₀ γ b) =
      GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters.gammaPi k l (PowerSeries.map (algebraMap O k) b))
    (hden : ∀ (T : LocLat G Qp LL O) (A : Ob k G) (q : ↥T.L.T →ₗ[O] (Fin A.m → k)), Onto T A q →
      ∀ t : Fin A.m → k, (∀ g, (W.resΓ g ∈ W.DelF ∨ W.resΓ g = γ) → A.ρ g t = t) → ∀ g, A.ρ g t = t)
    {n' : ℕ} [NeZero n'] (τ : ZMod n' → ZMod n) (hτ : Function.Bijective τ) (hτ1 : ∀ i, τ (i - 1) = τ i - 1) :
    ∃ F : DFun R n' G, Nonempty (Pres W F ι τ γ) := by sorry
