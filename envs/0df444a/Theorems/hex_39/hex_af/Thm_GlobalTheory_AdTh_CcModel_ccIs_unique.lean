-- Prove2me | Theorems.hex_39.hex_af.Thm_GlobalTheory_AdTh_CcModel_ccIs_unique
-- name    : GlobalTheory.AdTh.CcModel.ccIs_unique
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:15:23.233137+00:00
-- url     : https://prove2.me/theorems/39af7b47-cf91-50b6-822e-ccb929def3a2
-- title:
--   Cc Model: cc Is unique
-- statement:
--   The Cc Model construction uses the cc Is unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsGenReads.lean#L81-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsGenReads.lean#L81-L90

import Mathlib
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_6e.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLetterRowWeightDictionary
import Definitions.hex_8d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UniformisationComponentLatticesMarkings
import Definitions.hex_1e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnalyticFibreUnitFrameUniformisation
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_42.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGenReads
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.CcModel
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {θ : InfFam D} {V W : HSp D} {r : ℕ} {hr : W.rank = r} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E}
    {Dw : Datum H} {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {U : Unf Xo c σ r}
    {dict : GA D W → Σ k, Frame (U.X k).Ψ r} {mu : GA D W → ℂ} {x₀ : (D.host.E →+* ℂ) → Matrix (Fin r) (Fin r) ℂ}
    {om : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} {f₀ : WO V W → ℂ} {cc cc' : U.Comp → ℂ}

theorem GlobalTheory.AdTh.CcModel.ccIs_unique (hσ : GoodEmb c σ) (hU : IsUnf U) (h1 : 1 ≤ r) (h : CcIs θ V W hr U dict mu x₀ om f₀ cc)
    (h' : CcIs θ V W hr U dict mu x₀ om f₀ cc') (g γ : GA D W) (hg : AtComp θ W hr U.X dict x₀ g γ)
    (hd : (dict g).2 ∈ (U.X (dict g).1).dom) (hu : IsUnitFr (U.X (dict g).1) (dict g).2) (w : WO V W)
    (hw : w.map (finPart D) = 0) (hne : om (1, γ * g) f₀ w ≠ 0) : cc (dict g).1 = cc' (dict g).1 := by sorry
