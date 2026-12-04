-- Prove2me | Theorems.hex_33.hex_22.Thm_GlobalTheory_Cyc_Decomp_assemble
-- name    : GlobalTheory.Cyc.Decomp.assemble
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:24:01.643723+00:00
-- url     : https://prove2.me/theorems/3322e15d-0361-53f2-a2a8-dbc94e06ada7
-- title:
--   Decomp: assemble
-- statement:
--   The Decomp construction uses the assemble property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDecompletionFrameOfLattice.lean#L151-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDecompletionFrameOfLattice.lean#L151-L258

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_58.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeAlgebraMapOC
import Definitions.hex_b9.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceAlmostOntoOfLevels
import Definitions.hex_4e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OcTensorCoeffActionMatrixMultiplicativeStatement
import Definitions.hex_c5.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompletionFrameOfMatrixFormStatement
import Definitions.hex_fe.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFontaineThetaFrobeniusInverseShiftStatement
import Definitions.hex_9d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KapIdemMemInCStatement
import Definitions.hex_e3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OcTensorCoeffBasisCoordsMemCyclotomicLevelOfPoweStatement
import Definitions.hex_f5.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtRho1OfMemIdealPowerStatement
import Definitions.hex_26.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IoEquivariantStatement
import Definitions.hex_27.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankCountStatement
import Definitions.hex_12.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicLevelSubgroupMemWachSubgroupsStatement
import Definitions.hex_13.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimeEqMulPrimitiveRootSubOnePowStatement
import Definitions.hex_70.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAinfTensorLatticeSpecialisationStatement
import Definitions.hex_56.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemilinearIteratePrimePowSubMemFiltrationStatement
import Definitions.hex_9f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionSubMemSpanPowSuccStatement
import Definitions.hex_7b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegralStatement
import Definitions.hex_a5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeSandwichAinfStatement
import Definitions.hex_5b.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorPropertiesStatement
import Definitions.hex_4b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPrimitiveRootPrimePowSubOnePadicComplexStatement
import Definitions.hex_38.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDecompletionFrameOfLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.Decomp
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Cyc.Decomp.assemble (act : GQ l →* (PadicComplex l ≃+* PadicComplex l)) (χ : GQ l →* ℚ_[l]ˣ)
    (K LL : FinExt l) (m d f : ℕ) (M : GQ l → Matrix (Fin d) (Fin d) (PadicComplex l))
    (A : ↥(OL LL) → Matrix (Fin d) (Fin d) (PadicComplex l))
    (o : Module.Basis (Fin f) ℤ_[l] ↥(OL LL)) (R N ι : Type) [CommRing R] [AddCommGroup N]
    [Module R N] [Fintype ι] (b : Module.Basis ι R N) (e : Fin d ≃ Fin f × ι) (α : ↥(OL LL) → R)
    (φ : R →+* OCO LL) (Ψ : N →+ (Fin d → PadicComplex l)) (J : Ideal R) (g : GQ l)
    (hact : IsActC act) (hgen : IsGen χ K m g)
    (hM1 : ∀ i j, ContinuousOn (fun σ => M σ i j) (Gj K m))
    (hM2 : ∀ σ ∈ Gj K m, ∀ τ ∈ Gj K m, M (σ * τ) = M σ * M τ)
    (hM3 : ∀ σ ∈ Gj K m, ∀ τ ∈ Gj K m, (M τ).map (act σ) = M τ)
    (hΨ : ∀ a y, Ψ (a • y) = (lam o A (φ a)).mulVec (Ψ y))
    (hα : ∀ a, lam o A (φ (α a)) = A a)
    (hc : ∀ a k, kap o (φ a) k ∈ intC (Ks K m))
    (hs : ∀ a ∈ J, ∀ k, ‖kap o (φ a) k‖ < rho1 l)
    (hn : ∀ y i, ‖Ψ y i‖ ≤ 1)
    (hσ : ∀ σ ∈ Gj K m, ∀ y, ∃ y', Ψ y' = (M σ).mulVec (fun i => act σ (Ψ y i)))
    (hH : ∀ σ ∈ Hinf K, ∀ y, Ψ y = (M σ).mulVec (fun i => act σ (Ψ y i)))
    (hg : ∀ y, ∃ y', y' - y ∈ J • (⊤ : Submodule R N) ∧
      Ψ y' = (M g).mulVec (fun i => act g (Ψ y i)))
    (c u : PadicComplex l) (hu : ‖u‖ ≤ 1) (hcu : (l : PadicComplex l) = u * c)
    (hl : ∀ j, c • (Pi.single j 1 : Fin d → PadicComplex l) ∈
      AddSubgroup.closure {v | ∃ (x : OCO LL) (y : N), v = (lam o A x).mulVec (Ψ y)}) :
    ∃ (Dm : Matrix (Fin d) (Fin d) (PadicComplex l))
      (U : GQ l → Matrix (Fin d) (Fin d) (PadicComplex l)) (g : GQ l), IsDec act χ K m M Dm U g ∧
      ∀ a i j, (Dm⁻¹ * A a * Dm) i j ∈ intC (Ks K m) := by sorry
