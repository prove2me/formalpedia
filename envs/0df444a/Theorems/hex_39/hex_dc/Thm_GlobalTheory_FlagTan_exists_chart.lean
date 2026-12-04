-- Prove2me | Theorems.hex_39.hex_dc.Thm_GlobalTheory_FlagTan_exists_chart
-- name    : GlobalTheory.FlagTan.exists_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:43:35.451156+00:00
-- url     : https://prove2.me/theorems/39dc8bf5-7629-502f-a3dd-dbace18a0069
-- title:
--   Flag Tan: exists chart
-- statement:
--   The Flag Tan construction uses the exists chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsLocalRingTrivSqZeroExt.lean#L52-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsLocalRingTrivSqZeroExt.lean#L52-L66

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_e9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ChartCoverFOfSecBaseChange
import Definitions.hex_c4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeComposeInvertBaseChangeTriangular
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_f4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFrameChangeByMatrices
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.FrameEval
open GlobalTheory GlobalTheory.FlagTan
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {S T : Type} [CommRing S] [Algebra c.F S] [CommRing T] [Algebra c.F T]

theorem GlobalTheory.FlagTan.exists_chart [IsLocalRing S] (w w' : FrPt Xo c S) (hw : w'.x = w.x) :
    ∃ (p A : TRing c.F) (j : Sp p.R ⟶ Xo.XF c) (y₀ : FrPt Xo c p.R) (π : p.R →ₐ[c.F] A.R)
      (X : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) A.R) (s : (A.R)ˣ) (u : FrPt Xo c A.R)
      (a a' : A.R →ₐ[c.F] S), OpenChart j y₀ ∧ UnivFrame y₀ π X s u ∧ FrMap a u w ∧ FrMap a' u w' := by sorry
