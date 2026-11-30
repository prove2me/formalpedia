-- Prove2me | Theorems.hex_0d.hex_30.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_Lin_normSq_pos__b2d3c6de1567
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_Lin_normSq_pos__b2d3c6de1567
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:01:22.400466+00:00
-- url     : https://prove2.me/theorems/0d30d895-43d5-5804-ac23-c097cbb91f43
-- title:
--   P2 M Global Theory Companion Theory Ar Cusp Fam Ex Lin norm Sq pos  b2d3c6de1567: P2 M Global Theory Companion Theory Ar Cusp Fam Ex Lin norm Sq pos  b2d3c6de1567
-- statement:
--   The P2 M Global Theory Companion Theory Ar Cusp Fam Ex Lin norm Sq pos  b2d3c6de1567 construction uses the P2 M Global Theory Companion Theory Ar Cusp Fam Ex Lin norm Sq pos  b2d3c6de1567 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CuspDataOfFamily.lean#L291-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CuspDataOfFamily.lean#L291-L293

import Mathlib
import Definitions.hex_17.hex_bd.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUniqueLeftBasisCoordsAdicCompletion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_96.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsOver
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_27.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspDataOfFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.NineStatements GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.FamEx
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.FamEx GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.Lin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
variable {K : Type} {J : K → Type} {Ψ : Type}
variable {T : Set ((Σ k, J k) → ℂ)} {R : ((Σ k, J k) → ℂ) → RiemLat E g Λ} {w : (Σ k, J k) → ℂ}

theorem P2M_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_Lin_normSq_pos__b2d3c6de1567 (R : RiemLat E g Λ) {v : Λ} (hv : v ≠ 0) : 0 < R.normSq v := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Cusp».«FamEx».«Lin».«normSq_pos'» := P2M_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_Lin_normSq_pos__b2d3c6de1567
