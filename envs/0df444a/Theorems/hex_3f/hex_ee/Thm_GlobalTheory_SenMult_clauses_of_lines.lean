-- Prove2me | Theorems.hex_3f.hex_ee.Thm_GlobalTheory_SenMult_clauses_of_lines
-- name    : GlobalTheory.SenMult.clauses_of_lines
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:51:52.66482+00:00
-- url     : https://prove2.me/theorems/3feee679-3515-5dcf-b755-287d25e5a668
-- title:
--   Sen Mult: clauses of lines
-- statement:
--   The Sen Mult construction uses the clauses of lines property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AevalEqZeroOfDiag.lean#L447-L493
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AevalEqZeroOfDiag.lean#L447-L493

import Mathlib
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_f5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyOfDiagWith
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_c7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapDcrisEqDdRCrystallineUnramified
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankSpanImageEqCard
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanIsLinesOfGraded
import Definitions.hex_3f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPtPrimitiveRoot
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
import Definitions.hex_2f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeGradedOfLevelLe
import Definitions.hex_f6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalEqZeroOfDiag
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
open GlobalTheory GlobalTheory.SenMult
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen GlobalTheory.SenLines TensorProduct
open GlobalTheory.WachTie.MatF
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (J : O⟦X⟧ →ₐ[O] O⟦X⟧) (i : ZMod n)
open Formalism.MainNotions

theorem GlobalTheory.SenMult.clauses_of_lines [CharZero LL] [IsDomain O] [IsPrincipalIdealRing O] [IsFractionRing O LL]
    (hJ : QFrame W W.gam J) {r : ℕ} (b : Module.Basis (Fin r) (LetA O n) ↥(W.N T))
    (hb : ∀ k, (b k : W.DD T) ∈ W.NΔ T) (ζ : LL) (hζ : IsPrimitiveRoot ζ PD.p)
    (hχ' : ∀ k : ℤ, k ≠ 0 → algebraMap O LL (W.χΓ W.gam : O) ^ k ≠ 1)
    (hρ : ∀ f, W.lev i ζ (W.γA W.gam f) = rescale (algebraMap O LL (W.χΓ W.gam : O)) (W.lev i ζ f))
    (hγ : ∀ (x : ↥(W.N T)) hx (k : ℤ), W.levN T i ζ ⟨W.γD T W.gam x, hx⟩ k =
      algebraMap O LL (W.χΓ W.gam : O) ^ k • W.levN T i ζ x k)
    (u : Fin r → ℤ) (d : Fin r → T.V ⊗[Qp] BdR) (hd : LinearIndependent LL d)
    (hL : SpanIsLines (W.levN T i ζ) u d LL) (y k : ℕ) :
    Module.Free O (↥(tableLineDegreeTwo.ENΔ W T i y) ⧸ (tableLineDegreeTwo.EkNΔ W T i k).comap (tableLineDegreeTwo.ENΔ W T i y).subtype) ∧
      Module.Finite O (↥(tableLineDegreeTwo.ENΔ W T i y) ⧸ (tableLineDegreeTwo.EkNΔ W T i k).comap (tableLineDegreeTwo.ENΔ W T i y).subtype) ∧
      (∃ F : Finset ℤ, ∀ m ∈ tableLineDegreeTwo.ENΔ W T i y, Polynomial.aeval (W.γ T) (∏ x ∈ F,
        (Polynomial.X - Polynomial.C ((((DeltaInvariantLattices.uU W) ^ (-x) : Oˣ)) : O))) m ∈ tableLineDegreeTwo.EkNΔ W T i k) ∧
      ∀ x : ℤ, (Module.finrank O (↥(tableLineDegreeTwo.SenEig W T i y k x) ⧸
          (tableLineDegreeTwo.EkNΔ W T i k).comap (tableLineDegreeTwo.SenEig W T i y k x).subtype) : ℤ) =
        ∑ j ∈ Finset.Icc (1 - (k : ℤ)) (y : ℤ), ((Finset.univ.filter fun s => x - j = u s).card : ℤ) := by sorry
