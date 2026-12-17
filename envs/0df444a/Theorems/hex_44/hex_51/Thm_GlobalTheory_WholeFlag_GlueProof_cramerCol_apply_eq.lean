-- Prove2me | Theorems.hex_44.hex_51.Thm_GlobalTheory_WholeFlag_GlueProof_cramerCol_apply_eq
-- name    : GlobalTheory.WholeFlag.GlueProof.cramerCol_apply_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:58:55.325763+00:00
-- url     : https://prove2.me/theorems/445118a6-1316-5073-b0ae-7d0d295e2dfc
-- title:
--   Glue Proof: cramer Col apply eq
-- statement:
--   The Glue Proof construction uses the cramer Col apply eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeChartHeightBound.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeChartHeightBound.lean#L25-L32

import Mathlib
import Definitions.hex_65.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorAtMulTriangular
import Definitions.hex_f5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartLineBaseRegularStatement
import Definitions.hex_13.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartMinorRegularityStatement
import Definitions.hex_7b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartSectionDivisorStatement
import Definitions.hex_ff.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameDetIsUnitOfIsotropicStatement
import Definitions.hex_84.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CramerTriBlockTriangular
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZeroAtOfWLtOne
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameLeftInvMap
import Definitions.hex_19.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameGram
import Definitions.hex_20.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartHeightBound
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open MvPolynomial Formalism.BasicNotions.DV
open GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag
open GlobalTheory.Cartier GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.WholeFlag
open IsDedekindDomain GlobalTheory.WholeFlag.Glue GlobalTheory.WholeFlag.GlueProof
open scoped Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WholeFlag GlobalTheory.WholeFlag.GlueProof

theorem GlobalTheory.WholeFlag.GlueProof.cramerCol_apply_eq {K : Type} [Field K] {g : ℕ} (H : Matrix (Fin (g + g)) (Fin g) K)
    (Tm : Matrix (Fin g) (Fin g) K) (hT : Tm.BlockTriangular id) (hd : ∀ i, Tm i i ≠ 0)
    (σ : ∀ k : ℕ, Fin k → Fin (g + g)) (r : Fin (g + g)) (k : Fin g) :
    cramerCol H σ r k = minorAt (H * Tm⁻¹) ((k : ℕ) + 1) k.2 (Fin.snoc (σ k) r) /
      minorAt (H * Tm⁻¹) ((k : ℕ) + 1) k.2 (σ ((k : ℕ) + 1)) := by sorry
