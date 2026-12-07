-- Prove2me | Theorems.hex_42.hex_3e.Thm_GlobalTheory_CompanionTheory_NewformLiftDecay_selfDualLattice_projection_mem_of_unit_length
-- name    : GlobalTheory.CompanionTheory.NewformLiftDecay.selfDualLattice_projection_mem_of_unit_length
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:51.684485+00:00
-- url     : https://prove2.me/theorems/423eae73-a8d3-5383-97b9-0d52f77d4645
-- title:
--   Newform Lift Decay: self Dual Lattice projection mem of unit length
-- statement:
--   The Newform Lift Decay construction uses the self Dual Lattice projection mem of unit length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftRapidDecay.lean#L393-L428
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftRapidDecay.lean#L393-L428

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_55.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftRapidDecay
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

theorem GlobalTheory.CompanionTheory.NewformLiftDecay.selfDualLattice_projection_mem_of_unit_length (x : 𝔸[ℚ]) (a : Jd) (κ : KA) :
    ∃ (γ₀ : GL (Fin 2) ℚ) (z : UpperHalfPlane) (r : GL (Fin 2) ℝ), r.val * r.valᵀ = 1 ∧ z.im = md a ∧
      ∃ y ∈ integralFiniteGL ℚ 2, uni2 x * dg2 a 1 * κ.1 = dia2 γ₀ * realEmb (borelGL z * r) * finEmb ℚ 2 y := by sorry
