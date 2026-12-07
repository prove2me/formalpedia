-- Prove2me | Theorems.hex_47.hex_06.Thm_GlobalTheory_TwistCharRat_res_om_rat
-- name    : GlobalTheory.TwistCharRat.res_om_rat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:19:47.898145+00:00
-- url     : https://prove2.me/theorems/47061a6f-5749-57b4-b374-33c19a77cee7
-- title:
--   Twist Char Rat: res om rat
-- statement:
--   The Twist Char Rat construction uses the res om rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WittTowerRestrictionWeilCharacterRationalEqOne.lean#L63-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WittTowerRestrictionWeilCharacterRationalEqOne.lean#L63-L100

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertieStatement
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
import Definitions.hex_6f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedHeisenbergTermsPermutedRationalUnitary
import Definitions.hex_f1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittTowerRestrictionWeilCharacterRationalEqOne
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwistCharRat
local infixl:70 " ⬝ " => HMul.hMul
variable {D : D7}
set_option maxHeartbeats 1000000

theorem GlobalTheory.TwistCharRat.res_om_rat {V V' W : HSp D} {r : ℕ} {C : Matrix (Fin V.rank) (Fin r) D.host.E}
    {B : Matrix (Fin V.rank) (Fin V'.rank) D.host.E} (hs : IsIsoSplit V V' C B) {ψ : AddChar (AF D.host.F) ℂ}
    {χS χT : (AE D)ˣ →* Circle} {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} (hω : IsWeilDatumO ψ V W χS χT ω)
    {μ : Measure (Mx D W.rank r)} {𝓨 : Set (Mx D W.rank r)} (hμ : IsCovolOne (ratMx D W.rank r) μ 𝓨)
    {γ : GA D W} (hγ : γ ∈ GQ W) {f : WO V W → ℂ} (hf : IsThetaFunO ψ V W f) (x : WO V' W) :
    res V V' W C B μ 𝓨 (ω (1, γ) f) x = res V V' W C B μ 𝓨 f (Formalism.L2.Theta.mt W γ⁻¹ ⬝ x) := by sorry
