-- Prove2me | Theorems.hex_23.hex_bc.Thm_GlobalTheory_BaseABC_exists_lift
-- name    : GlobalTheory.BaseABC.exists_lift
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:14:55.860213+00:00
-- url     : https://prove2.me/theorems/23bc21da-d816-5ad5-b23b-96a7594962bb
-- title:
--   Base ABC: exists lift
-- statement:
--   The Base ABC construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PhiGammaReductionBaseLatticeBounds.lean#L175-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PhiGammaReductionBaseLatticeBounds.lean#L175-L196

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_41.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReductionStatement
import Definitions.hex_1d.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachDeltaInvariantsReductionIsLatticeStatement
import Definitions.hex_60.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaReductionBaseLatticeBounds
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f8.hex_c9.Thm_GlobalTheory_PadicUnitGen_exists_lift
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_TorsionCard_exists_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BaseABC
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n₀ : ℕ}
    (W : LocWach PD LL O v n₀)
variable {k : Type} [Field k] [Algebra O k] {l : ℕ} [Fact l.Prime] [CharP k l] {n : ℕ} {R : RingPG k l}
  {ι : k⸨X⸩ →ₐ[k] k⸨X⸩}
variable {W}

theorem GlobalTheory.BaseABC.exists_lift (hι : GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters.IsCyclotomic R ι) (hp : PD.p = l) (hs : W.s = 1)
    (hk : Function.Surjective (algebraMap O k)) :
    ∃ u : O⟦X⟧, ∀ (t : ZMod n₀) (w : ℕ), ι ((PowerSeries.X ^ w : k⟦X⟧) : k⸨X⸩) =
      ((PowerSeries.map (algebraMap O k) (((fun _ => u ^ w) * (W.Q ^ w * letE t) : LetA O n₀) t) : k⟦X⟧) :
        k⸨X⸩) := by sorry
