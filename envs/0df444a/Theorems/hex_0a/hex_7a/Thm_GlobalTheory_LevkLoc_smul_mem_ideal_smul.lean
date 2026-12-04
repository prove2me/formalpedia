-- Prove2me | Theorems.hex_0a.hex_7a.Thm_GlobalTheory_LevkLoc_smul_mem_ideal_smul
-- name    : GlobalTheory.LevkLoc.smul_mem_ideal_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:30:16.734593+00:00
-- url     : https://prove2.me/theorems/0a7a8f38-d53d-5b31-a393-3ddf92e8ec01
-- title:
--   Levk Loc: smul mem ideal smul
-- statement:
--   The Levk Loc construction uses the smul mem ideal smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CongruenceModPrimeOfPolarisationIdealTimesLattic.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CongruenceModPrimeOfPolarisationIdealTimesLattic.lean#L31-L37

import Mathlib
import Definitions.hex_73.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThPDatumEq
import Definitions.hex_52.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CmHostFractionalIdealPartitionOfUnityStatement
import Definitions.hex_12.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmulMemHermitianLatticeAdelicCompletionOfSmulLeStatement
import Definitions.hex_09.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CongruenceModPrimeOfPolarisationIdealTimesLattic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevkLoc

theorem GlobalTheory.LevkLoc.smul_mem_ideal_smul {D : D7} {k : ℕ} {Λ ΛT : Lt D.host.E k} (P : Ideal (𝓞 D.host.E)) (c : D.host.E)
    (h : ∀ x ∈ Λ, c • x ∈ ΛT) : ∀ x ∈ P • Λ, c • x ∈ P • ΛT := by sorry
