-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.Stab.order_unit_coordinate_of_valuation_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:42:19.807463+00:00
-- url     : https://prove2.me/submissions/d72bf3ca-2ebf-41e7-b801-e96f3af3036f

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_70.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedThetaValueIndicator
import Definitions.hex_db.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralBasisLocalIntegrality
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_3c.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteNormOneUnitsTrivialValuation
import Theorems.hex_ab.hex_61.Thm_GlobalTheory_CompanionTheory_FexTheta_Stab_ord_alg_eq_zero_iff
import Theorems.hex_23.hex_fc.Thm_GlobalTheory_CompanionTheory_FexTheta_Stab_degreeOneEmbedding_ne_zero
import Theorems.hex_01.hex_ab.Thm_GlobalTheory_CompanionTheory_FexTheta_Stab_order_degreeOneEmbedding_eq_zero_iff
import Theorems.hex_1e.hex_c5.Thm_GlobalTheory_CompanionTheory_FexTheta_Stab_order_unit_field_datum_zero
import Theorems.hex_de.hex_e7.Thm_GlobalTheory_CompanionTheory_FexTheta_Stab_split_datum_unit_coordinate
import Theorems.hex_f1.hex_26.Thm_GlobalTheory_CompanionTheory_BaseChangeFunctionalEquation_places_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.Stab
variable {K : Type} [Field K] [NumberField K]
variable {c : HeckeCharacter K} {v : Pl}
namespace GlobalTheory.CompanionTheory.FexTheta.Stab
theorem _root_.solution (h2 : Module.finrank ℚ K = 2) (L : LM c v) (hok : L.ok) (κ : Kˣ)
    (h : (pl L).valuation K (κ : K) = 1) : ord ((k1 L κ : (Qv v)ˣ) : Qv v) = 0 := by
  cases L with
  | @sp w₁ w₂ i₁ i₂ Φ =>
    obtain ⟨-, d₁, -⟩ := GlobalTheory.CompanionTheory.BaseChangeFunctionalEquation.places_split h2 v w₁ w₂ hok.1
    rw [split_datum_unit_coordinate w₁ w₂ Φ κ (degreeOneEmbedding_ne_zero v w₁ d₁ κ), order_degreeOneEmbedding_eq_zero_iff v w₁ d₁, ord_alg_eq_zero_iff]
    exact h
  | @ns w i σ η Φ => exact order_unit_field_datum_zero w σ η Φ κ
end GlobalTheory.CompanionTheory.FexTheta.Stab
