-- Prove2me | Theorems.hex_24.hex_0d.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_valAt__eq_dfd8b5072579
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_valAt__eq_dfd8b5072579
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:06:31.682539+00:00
-- url     : https://prove2.me/theorems/240d3e7e-2c01-5c8d-a6ac-99ac39173c62
-- title:
--   P2 M Global Theory Companion Theory Ar Sl Tors Arch val At  eq dfd8b5072579: P2 M Global Theory Companion Theory Ar Sl Tors Arch val At  eq dfd8b5072579
-- statement:
--   The P2 M Global Theory Companion Theory Ar Sl Tors Arch val At  eq dfd8b5072579 construction uses the P2 M Global Theory Companion Theory Ar Sl Tors Arch val At  eq dfd8b5072579 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TorsionValueNormEqThetaNorm.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TorsionValueNormEqThetaNorm.lean#L59-L60

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_61.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TorsionValueNormEqThetaNorm
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
variable {X Y : Scheme.{0}}

theorem P2M_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_valAt__eq_dfd8b5072579 (x : Sp ℂ ⟶ X) (U : X.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U) (f : Γ(X, U)) : valAt' x U f = ev x U h f := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Sl».«TorsArch».«valAt'_eq» := P2M_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_valAt__eq_dfd8b5072579
