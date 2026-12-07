-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NewformLiftDecay.exists_level_idele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:19:08.219269+00:00
-- url     : https://prove2.me/submissions/1c1f972d-be2a-479b-ad3d-a0ec4dbc1900

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_55.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftRapidDecay
import Theorems.hex_d0.hex_ab.Thm_GlobalTheory_CompanionTheory_NewformLiftDecay_ord_int_unit
import Theorems.hex_ec.hex_88.Thm_GlobalTheory_CompanionTheory_NewformLiftDecay_unit_entry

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
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Automorphic.AdelicGLn (integralFiniteGL FiniteAdelicGL prodEquiv)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate MatrixGroups ModularForm
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftDecay
namespace GlobalTheory.CompanionTheory.NewformLiftDecay
theorem _root_.solution (N : ℕ) [NeZero N] (u : FiniteAdelicGL ℚ 2) (hu : u ∈ Gamma0Level N) :
    ∃ d : Afˣ, (∀ v : Pl, ord (lf v d : Qv v) = 0) ∧
      ∀ v : Pl, pOf v ∣ N → (lf v d : Qv v) = (glAt v u : Matrix (Fin 2) (Fin 2) (Qv v)) 1 1 := by
  classical
  let e : ∀ v : Pl, (v.adicCompletionIntegers ℚ)ˣ := fun v =>
    if h : pOf v ∣ N then (unit_entry hu v h).choose else 1
  refine ⟨IdeleGroup.toFinite ℚ (IdeleGroup.ofIntegerUnits 1 e), fun v => ord_int_unit v (e v), fun v hv => ?_⟩
  have h : e v = (unit_entry hu v hv).choose := dif_pos hv
  have h2 := (unit_entry hu v hv).choose_spec
  rw [← h] at h2
  exact h2
end GlobalTheory.CompanionTheory.NewformLiftDecay
