-- Prove2me | Theorems.hex_44.hex_ec.Thm_GlobalTheory_DelParam_exists_lift_base
-- name    : GlobalTheory.DelParam.exists_lift_base
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:46:36.829363+00:00
-- url     : https://prove2.me/theorems/44ecce2e-1333-5890-869c-fdeee991f75b
-- title:
--   Del Param: exists lift base
-- statement:
--   The Del Param construction uses the exists lift base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValOfPowAssociated.lean#L163-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValOfPowAssociated.lean#L163-L192

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_31.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FreeAndInvariantsGen
import Definitions.hex_1c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValOfPowAssociated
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
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.CycFr GlobalTheory.WachTie GlobalTheory.TorsionCard
open GlobalTheory GlobalTheory.DelParam
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) {l : ℕ} [Fact l.Prime]
variable (χ : W.Gam →* ℤ_[l]ˣ)
variable [IsDomain O] [CharZero O] [Algebra ℤ_[l] O] (hp : PD.p = l)
  (hχ : ∀ g, algebraMap ℤ_[l] O (χ g : ℤ_[l]) = (W.χΓ g : O))
include hp hχ
omit [IsDomain O] [CharZero O] [Algebra ℤ_[l] O] hp hχ

theorem GlobalTheory.DelParam.exists_lift_base {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
    (f : O →+* Ω) (hf : Function.Injective f) {e : ℕ} (ϖ : Fin e → O) (hϖ : Function.Injective ϖ)
    (h1 : ∀ τ, ∃ ζ : O, IsPrimitiveRoot ζ l ∧ ϖ τ = nrm W χ ζ)
    (h2 : ∀ ζ : O, IsPrimitiveRoot ζ l → ∃ τ, ϖ τ = nrm W χ ζ) :
    ∃ E₁ : Polynomial F, E₁.map (algebraMap F Ω) =
      (∏ τ, (Polynomial.X - Polynomial.C (ϖ τ))).map f := by sorry
