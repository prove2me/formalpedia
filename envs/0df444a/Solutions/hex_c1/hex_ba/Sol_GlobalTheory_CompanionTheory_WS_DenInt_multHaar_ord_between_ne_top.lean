-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WS.DenInt.multHaar_ord_between_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:43.549356+00:00
-- url     : https://prove2.me/submissions/46661db4-7380-4e72-bea3-d3d1117848ab

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_34.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableSplitWhittakerDensity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WS GlobalTheory.CompanionTheory.WS.DenInt
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.WS.DenInt
theorem _root_.solution (a b : ℤ) :
    multHaar F {u : Fˣ | a ≤ ord (u : F) ∧ ord (u : F) ≤ b} ≠ ⊤ := by
  have hsub : {u : Fˣ | a ≤ ord (u : F) ∧ ord (u : F) ≤ b} ⊆
      ⋃ k ∈ Finset.Icc a b, ordShell F k := by
    intro u hu
    exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_Icc.mpr hu)) rfl
  refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
  exact (measure_biUnion_lt_top (Finset.finite_toSet _) fun k _ => by
    rw [multHaar_ordShell]; exact ENNReal.one_lt_top).ne
end GlobalTheory.CompanionTheory.WS.DenInt
