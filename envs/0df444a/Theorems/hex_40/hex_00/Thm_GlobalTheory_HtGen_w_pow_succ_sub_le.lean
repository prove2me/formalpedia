-- Prove2me | Theorems.hex_40.hex_00.Thm_GlobalTheory_HtGen_w_pow_succ_sub_le
-- name    : GlobalTheory.HtGen.w_pow_succ_sub_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:35:12.25219+00:00
-- url     : https://prove2.me/theorems/40000cc7-ba4e-5a50-9f90-1c0b90d72b7e
-- title:
--   Ht Gen: w pow succ sub le
-- statement:
--   The Ht Gen construction uses the w pow succ sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericOverPower.lean#L18-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericOverPower.lean#L18-L39

import Mathlib
import Definitions.hex_d0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitKOfIsAlgClosed
import Definitions.hex_ad.hex_85.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LinearIndependentOfCutSec
import Definitions.hex_17.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricShiftElement
import Definitions.hex_6a.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WAddLeMax
import Definitions.hex_14.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericOverPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ArInt GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.VertForm GlobalTheory.HtGen
open Formalism.MainNotions.DIV.Cons (intO)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HtGen

theorem GlobalTheory.HtGen.w_pow_succ_sub_le {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} (e : TrueGeo.Ext v)
    (α β : AlgebraicClosure F) {E : ℝ} (hE : 0 ≤ E) (hα : e.w α * E ≤ 1) (hβ : e.w β * E ≤ 1) (k : ℕ) :
    e.w (α ^ (k + 1) - β ^ (k + 1)) * E ^ (k + 1) ≤ e.w (α - β) * E := by sorry
