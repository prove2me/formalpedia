-- Prove2me | Theorems.hex_31.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_bdryChart_of_hol
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.exists_bdryChart_of_hol
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:23:25.249491+00:00
-- url     : https://prove2.me/theorems/31fd89db-be9e-5b4a-be17-e62bc0244317
-- title:
--   Flat: exists bdry Chart of hol
-- statement:
--   The Flat construction uses the exists bdry Chart of hol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsBdryChartOfHol.lean#L62-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsBdryChartOfHol.lean#L62-L115

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_82.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModelOfIsLieBasis
import Definitions.hex_d0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAffineLieBasisBaseChange
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_a6.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsBdryChartOfHol
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open GlobalTheory.CompanionTheory.Ar.Flat.BdryModel

theorem GlobalTheory.CompanionTheory.Ar.Flat.exists_bdryChart_of_hol : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (σ : KA l →+* ℂ) (Z : Scheme.{0}) (t : SAB H Z) (U : Scheme.{0}) (j : U ⟶ Z) (k : U ⟶ Xo.X) (tU : SAB H U) (n a : ℕ) (y : (Fin n → ℂ) → (Sp ℂ ⟶ Z)), a ≤ n → IsOpenImmersion j → Nonempty (SABMap tU t j) → Nonempty (SABMap tU Xo.univ.t k) → IsHolTo (Metric.ball 0 1) y → (∀ z ∈ punct n a 1, ∃ p : Sp ℂ ⟶ U, p ≫ j = y z ∧ p ≫ k ≫ Xo.s = spMap σ) → ∃ (ρ : ℝ) (C : BdryChart Xo σ n a) (i : Sp C.R ⟶ Z) (e : C.V ⟶ U), 0 < ρ ∧ ρ ≤ 1 ∧ IsOpenImmersion i ∧ Nonempty (SABMap C.t t i) ∧ e ≫ j = C.j ≫ i ∧ e ≫ k = C.k ∧ ∀ z ∈ Metric.ball (0 : Fin n → ℂ) 1, spMap (C.ψ z) ≫ i = y ((ρ : ℂ) • z) := by sorry
