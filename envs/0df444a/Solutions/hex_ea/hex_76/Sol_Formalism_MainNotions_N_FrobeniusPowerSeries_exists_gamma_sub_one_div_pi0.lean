-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.exists_gamma_sub_one_div_pi0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:56:44.165509+00:00
-- url     : https://prove2.me/submissions/c65fcfff-1ac8-4cff-97b9-5a1a5b88457d

import Definitions.hex_27.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaOnLevels
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_e1.hex_78.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ContentStep
import Definitions.hex_e9.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsCyclotomicCharQuotient
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_36.hex_cb.Thm_Formalism_MainNotions_LiftingTheory_gen_one_crys
import Theorems.hex_bb.hex_a1.Thm_Formalism_MainNotions_LiftingTheory_lifta_ring_of
import Theorems.hex_27.hex_96.Thm_Formalism_MainNotions_LiftingTheory_uniformizer_ring_and_module_clauses
import Theorems.hex_41.hex_f3.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta___spec_7b04f26ea967


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable [FiniteDimensional Qp LL]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution (W : LocWach PD LL O v n) (hP9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W) (hcase : Formalism.MainNotions.LiftingTheory.CaseA W)
    (T : LocLat G Qp LL O) :
    ∃ dop : W.DD T →ₗ[O] W.DD T, ∀ y, W.π₀ • dop y = W.γ T y - y := by
  have hπ : IsUnit (algebraMap (LetA O n) W.EE W.π₀) :=
    (Formalism.MainNotions.LiftingTheory.lifta_ring_of W
      (Formalism.MainNotions.LiftingTheory.uniformizer_ring_and_module_clauses W hP9 hcase W.one (Formalism.MainNotions.LiftingTheory.gen_one_crys W)).1).πU
  obtain ⟨c, hc⟩ := hπ.exists_right_inv
  exact ⟨Formalism.MainNotions.LiftingTheory.lifta_δ W T c, Formalism.MainNotions.LiftingTheory.lifta_δ_spec W T c hc⟩
end Formalism.MainNotions.N.FrobeniusPowerSeries
