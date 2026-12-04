-- Prove2me | Theorems.hex_12.hex_46.Thm_GlobalTheory_FrobDescent_descent_of_tie
-- name    : GlobalTheory.FrobDescent.descent_of_tie
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:53:07.998293+00:00
-- url     : https://prove2.me/theorems/1246b1b1-974f-5508-8bd0-645b18a0126d
-- title:
--   Frob Descent: descent of tie
-- statement:
--   The Frob Descent construction uses the descent of tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfFrobeniusEquationCyclotomicFixed.lean#L613-L668
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfFrobeniusEquationCyclotomicFixed.lean#L613-L668

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_fa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootEqOfNormLt
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_aa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicLevelSubgroupMemWachSubgroups
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Decompl
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FrobDescent
open GlobalTheory.TorsionBoundCompare
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n} {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
    (E : EtTie W RA RW inclR φR gR πA)

theorem GlobalTheory.FrobDescent.descent_of_tie (hO : Function.Injective (algebraMap O LL)) {p : ℕ} (hp : PD.p = p)
    (hp2 : 2 ≤ p)
    (h3 : ∀ m x, Near (inclR : RA →+* RW) p (inclR πA) m x →
      Near (inclR : RA →+* RW) p (inclR πA) (p * m) (φR x))
    (meet : ∀ x, (∀ m, Near (inclR : RA →+* RW) p (inclR πA) m x) → ∃ r, x = (p : RW) * r)
    (tf : ∀ x : RW, (p : RW) * x = 0 → x = 0)
    (sep : ∀ x : RW, (∀ k : ℕ, (p : RW) ^ k ∣ x) → x = 0)
    (hO' : ∀ c : O, (p : O) ∣ c ∨ ∃ (d : O) (k : ℕ), (p : O) = c * d ∧ (p : O) ∣ d ^ k)
    (h2 : ∀ x, (∀ g, W.resΓ g = 1 → gR g x = x) → ∀ m,
      ∃ u ∈ perfE E hO p, Near (inclR : RA →+* RW) p (inclR πA) m (x - u))
    {I : Type} [Fintype I] (M : I → I → W.EE) (c : I → W.EE) (w : I → RW)
    (hw : ∀ g, W.resΓ g = 1 → ∀ i, gR g (w i) = w i)
    (hc : ∀ i, w i = ∑ j, E.ioE (M i j) * φR (w j) + E.ioE (c i)) (i : I) :
    ∃ e, E.ioE e = w i := by sorry
