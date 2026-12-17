-- Prove2me | Theorems.hex_2f.hex_ed.Thm_GlobalTheory_ConstLatRel_w_lt_one
-- name    : GlobalTheory.ConstLatRel.w_lt_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:57:42.379486+00:00
-- url     : https://prove2.me/theorems/2fed1765-654c-5c36-8644-c51f26143250
-- title:
--   Const Lat Rel: w lt one
-- statement:
--   The Const Lat Rel construction uses the w lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenbasisEquationDataPrimePower.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenbasisEquationDataPrimePower.lean#L25-L34

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_85.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalizationNearDistinctEigenvaluesStatement
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_17.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfIsGenerated
import Definitions.hex_5b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSetResidueLogBound
import Definitions.hex_20.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenbasisEquationDataPrimePower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstLatRel
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.ConstLatRel.w_lt_one {v : HeightOneSpectrum (𝓞 F)} (e : Ext v) {p : ℕ} (hv : resP v = p) :
    e.w (p : AlgebraicClosure F) < 1 := by sorry
