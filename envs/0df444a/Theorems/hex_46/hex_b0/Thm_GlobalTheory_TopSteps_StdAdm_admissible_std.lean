-- Prove2me | Theorems.hex_46.hex_b0.Thm_GlobalTheory_TopSteps_StdAdm_admissible_std
-- name    : GlobalTheory.TopSteps.StdAdm.admissible_std
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:02:35.931129+00:00
-- url     : https://prove2.me/theorems/46b02bb9-22b1-5d67-a59a-9fbb5affd35b
-- title:
--   Std Adm: admissible std
-- statement:
--   The Std Adm construction uses the admissible std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleStd.lean#L355-L376
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleStd.lean#L355-L376

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleStd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open TensorProduct
open scoped LaurentSeries PowerSeries Pointwise
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.StdAdm
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {n : ℕ} {emb : ZMod n → (K₀ →ₐ[Qp] LL)}
    {Γ : GalData G Qp LL O}

theorem GlobalTheory.TopSteps.StdAdm.admissible_std [IsTopologicalRing LL] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O LL]
    [CharZero LL] (hlam : Irreducible Γ.lam) {r : ℕ} {D : TopData n r} (hD : IsTopGal PD emb D Γ)
    (hsum : SumRule PD emb O) (htw : TwistRule PD emb O) (hε : IsCrysChar PD emb Γ.ε (fun _ => -1))
    (hc : QuotSum PD emb Γ D.t D.Ut) :
    (∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X], Admissible PD emb Γ D.t D.Ut (coefRep Γ.W₀ X)) ∧
    ∀ c : ℕ, 1 ≤ c → c ≤ D.t → ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X],
      Admissible PD emb Γ D.t D.Ut (coefRep (Γ.Wchi c) X) := by sorry
