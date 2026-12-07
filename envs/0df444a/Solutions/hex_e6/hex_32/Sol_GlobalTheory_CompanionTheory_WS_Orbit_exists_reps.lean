-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WS.Orbit.exists_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:17:52.286832+00:00
-- url     : https://prove2.me/submissions/273c90e8-6e55-4f33-848e-5455478c9d87

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_72.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeAnnulusCosetDecomposition
import Theorems.hex_5c.hex_67.Thm_GlobalTheory_CompanionTheory_WS_Orbit_zero_mem_Ln
import Theorems.hex_e2.hex_79.Thm_GlobalTheory_CompanionTheory_WS_Orbit_Ln_add
import Theorems.hex_f0.hex_c0.Thm_GlobalTheory_CompanionTheory_WS_Orbit_Ln_neg
import Theorems.hex_e3.hex_55.Thm_GlobalTheory_CompanionTheory_WS_Orbit_isOpen_Ln
import Theorems.hex_85.hex_20.Thm_GlobalTheory_CompanionTheory_WS_Orbit_exists_equivalence_class_representatives
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
import Theorems.hex_1d.hex_a4.Thm_GroundTheory_LocalField_CongrData_smul
import Theorems.hex_85.hex_35.Thm_GroundTheory_LocalField_isCompact_unitFiltrationUnits


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WS GlobalTheory.CompanionTheory.WS.Orbit
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.WS.Orbit
theorem _root_.solution (n : ℤ) (x : F × F) :
    ∃ s : Finset Fˣ, (∀ t ∈ s, t ∈ unitFiltrationUnits F 0) ∧
      (∀ t ∈ unitFiltrationUnits F 0, ∃ t' ∈ s, ((t : F) - t') • x ∈ Ln F n) ∧
      ∀ t ∈ s, ∀ t' ∈ s, ((t : F) - t') • x ∈ Ln F n → t = t' := by
  have hopen : ∀ c : Fˣ, IsOpen {t : Fˣ | ((t : F) - c) • x ∈ Ln F n} := fun c =>
    (isOpen_Ln n).preimage
      (((Units.continuous_val.sub continuous_const).smul continuous_const))
  obtain ⟨T, hT, hcov⟩ := (isCompact_unitFiltrationUnits (K := F) 0).elim_nhds_subcover
    (fun c => {t : Fˣ | ((t : F) - c) • x ∈ Ln F n})
    (fun c _ => (hopen c).mem_nhds (by
      rw [Set.mem_setOf_eq, sub_self, zero_smul]
      exact zero_mem_Ln))
  obtain ⟨s, h1, h2, h3⟩ := exists_equivalence_class_representatives (fun a b : Fˣ => ((a : F) - b) • x ∈ Ln F n)
    (fun a => by
      rw [sub_self, zero_smul]
      exact zero_mem_Ln)
    (fun a b h => by
      have := Ln_neg h
      rwa [← neg_smul, neg_sub] at this)
    (fun a b c h h' => by
      have := Ln_add h h'
      rwa [← add_smul, sub_add_sub_cancel] at this) T
  refine ⟨s, fun t ht => hT t (h1 t ht), fun t ht => ?_, h3⟩
  obtain ⟨c, hc, hct⟩ := Set.mem_iUnion₂.1 (hcov ht)
  obtain ⟨t', ht', hR⟩ := h2 c hc
  refine ⟨t', ht', ?_⟩
  have := Ln_add hct hR
  rwa [← add_smul, sub_add_sub_cancel] at this
end GlobalTheory.CompanionTheory.WS.Orbit
