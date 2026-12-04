-- Prove2me | solution 1 for GlobalTheory.ShortSpanCompare.exact_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:21:34.618573+00:00
-- url     : https://prove2.me/submissions/ec3a2ec6-d0be-4534-b13b-c8d0bd6d2102

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_36.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_StandardFourierShortSpan
import Definitions.hex_e5.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MultAddMultConjugate
import Definitions.hex_ca.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPowLeHalfPart
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricLiftsOfFrames
import Definitions.hex_eb.hex_88.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmAMemSpanShort
import Definitions.hex_e3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NoCommonZeroIffOfSec
import Definitions.hex_5a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ShortSpanUnitOfExactValues
import Theorems.hex_48.hex_d1.Thm_GlobalTheory_ShortSpanCompare_seriesData_std_iff
import Theorems.hex_7c.hex_4f.Thm_GlobalTheory_ShortSpanCompare_valueLaw_iff
import Theorems.hex_d7.hex_bc.Thm_GlobalTheory_ShortSpanCompare_isBeLat_std
import Theorems.hex_7e.hex_59.Thm_GlobalTheory_ShortSpanCompare_ValueLaw_scale
import Theorems.hex_27.hex_1c.Thm_GlobalTheory_ShortSpanCompare_exists_neg_cls
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_26.hex_4a.Thm_GlobalTheory_LatticeBetaCompare_isBe_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShortSpanCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleHarmonicLattice GlobalTheory.IndefiniteRowSideFullHecke.ReflexNormIndexIdeal GlobalTheory.IndefiniteRowSideFullHecke.NormFactorThetaValue GlobalTheory.IndefiniteRowSideFullHecke.DeltaDatumCombinedCoefficient GlobalTheory.IndefiniteRowSideFullHecke.StandardFourierShortSpan
open GlobalTheory.IndefiniteRowSideFullHecke.LevelSpanSeparation hiding zetaM
open GlobalTheory.IndefiniteRowSideFullHecke.RamifiedCoverPairIsomorphism hiding IsShortRule shortGen ShortInCusp
open GlobalTheory.GenusLatCompare GlobalTheory.LevelCoverCompare GlobalTheory.ShortDatumEq GlobalTheory.ShortValueCompare GlobalTheory.TransferCompare
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
variable (Xo c) (nab : NabV Xo c)
variable {Xo c nab}
variable (Xo c nab)
variable {Xo c nab}
namespace GlobalTheory.ShortSpanCompare
theorem _root_.solution (h : ValuesWellDefined Xo c nab) : StdValuesExact Xo c nab ↔ StdFourier Xo c nab := by
  have h0 : ∀ {n : ℕ} {β : c.F}, IsBeLat Dw c (Lat.std E n) β → β ≠ 0 := fun h =>
    LatticeBetaCompare.isBe_ne_zero (latIdeal_ne_bot _) h
  constructor
  · intro H n N β x₀ a P hd
    obtain ⟨x0, rfl⟩ := exists_neg_cls x₀
    obtain ⟨hN, hβ, hP⟩ := seriesData_std_iff.1 hd
    have := (H n N a x0 P hN hP).scale (h0 (isBeLat_std n)) (h0 hβ)
    rw [inv_mul_cancel₀ (h0 (isBeLat_std n)), _root_.one_mul] at this
    exact (valueLaw_iff h hd.2.1 (h0 hβ) hP _ x0).1 this
  · intro H n N a x0 P hN hP
    have hd := (seriesData_std_iff (nab := nab)).2 ⟨hN, isBeLat_std n, hP⟩
    exact (valueLaw_iff h hd.2.1 (h0 hd.2.2.1) hP _ x0).2 (H n N _ (-cls l x0) a P hd)
end GlobalTheory.ShortSpanCompare
