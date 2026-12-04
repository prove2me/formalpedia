-- Prove2me | Theorems.hex_04.hex_b3.Thm_MainStatements_Flath2_inner_apply_homDS
-- name    : MainStatements.Flath2.inner_apply_homDS
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:28:11.411666+00:00
-- url     : https://prove2.me/theorems/04b397f4-f2e6-58c9-af8a-cbb0d6295e81
-- title:
--   Flath2: inner apply hom DS
-- statement:
--   The Flath2 construction uses the inner apply hom DS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/FlatHermitianReps/AdmissibleRepresentationFactorisation.lean#L63-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/FlatHermitianReps/AdmissibleRepresentationFactorisation.lean#L63-L76

import Definitions.hex_99.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitePartActDiscreteSeriesHomFactorwise
import Definitions.hex_53.hex_7f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_IrredSt
import Definitions.hex_a0.hex_0b.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_AdmissibleRepresentationFactorisation
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.PRep (IsAdmissible)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped InnerProductSpace
open MainStatements MainStatements.Flath2
open GlobalTheory.PRep (fixed smoothPart smoothRep IsSmooth)
open scoped Topology
set_option maxHeartbeats 400000

theorem MainStatements.Flath2.inner_apply_homDS {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {π : GA D V →* (H →L[ℂ] H)}
    (hπ : IsUnitaryRep π) {K : Subgroup (GfC V)} {Φ : ContinuousMultilinearMap ℂ M.H H} (hΦ : Φ ∈ homDS M π ⊤)
    (hfix : ∀ k ∈ K, ∀ y, π (k : GA D V) (Φ y) = Φ y) (g : GA D V) (hg : toFin V g ∈ K) :
    ⟪Φ (fun τ => unitVec (M.H τ)), π g (Φ (fun τ => unitVec (M.H τ)))⟫_ℂ =
      ⟪Φ (fun τ => unitVec (M.H τ)), Φ (fun τ => unitVec (M.H τ))⟫_ℂ * phiDS M g := by sorry
