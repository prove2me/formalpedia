-- Prove2me | Theorems.hex_40.hex_eb.Thm_GlobalTheory_TwInputs_JoinModel_base_of_untw
-- name    : GlobalTheory.TwInputs.JoinModel.base_of_untw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:08:54.523591+00:00
-- url     : https://prove2.me/theorems/40eb4e5c-f6cc-5f77-9907-d3cdd10f5bdd
-- title:
--   Join Model: base of untw
-- statement:
--   The Join Model construction uses the base of untw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsEmptyOfNotAll.lean#L237-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsEmptyOfNotAll.lean#L237-L248

import Mathlib
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoreEq
import Definitions.hex_56.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyExtAnd
import Definitions.hex_d4.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RootsOfUnityRingLeWittIntegers
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterIdeleCharacterMatchUnique
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_02.hex_13.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscriminantRealSubfield
import Definitions.hex_99.hex_61.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_RamDiscr
import Definitions.hex_63.hex_70.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsEmptyOfNotAll
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwInputs GlobalTheory.TwInputs.JoinModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.NX ReciprocityTheory.Gal
  NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Col2 GlobalTheory.HeightCounting GlobalTheory.SeriesTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
variable {hL : GlobalTheory.Published.LocalLanglandsGL} {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {Z : w.Lt}
  {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}
variable {t : RowsT K w Z Wt p0} {nch : NChoice (w.D Z)} {n : NchT w Z Wt nch} {xd : ThData (w.D Z)} {c : NCore hL t n}

theorem GlobalTheory.TwInputs.JoinModel.base_of_untw {hH hV hs} (Y : SerSide (realOf t hH hV hs) (twEOf xd)) (hT : T = TwDat.untw B T.pl) (v : B.places.Pl)
    (hv : (w.D Z).what₂.muAt v ≠ (w.D Z).what₂.mu0) : BaseTup Y (nch.twI v) := by sorry
