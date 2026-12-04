-- Prove2me | Theorems.hex_25.hex_e1.Thm_GlobalTheory_Mem_Col2_DetProj_valuation_eq_exp
-- name    : GlobalTheory.Mem.Col2.DetProj.valuation_eq_exp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:44:14.733348+00:00
-- url     : https://prove2.me/theorems/25e1c865-823f-50c0-8fd3-7009edc9a289
-- title:
--   Det Proj: valuation eq exp
-- statement:
--   The Det Proj construction uses the valuation eq exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValuedCompAtDetIdl.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValuedCompAtDetIdl.lean#L16-L19

import Mathlib
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedCompAtDetIdl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF)
open GlobalTheory.CharValCompare (IsFr)
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.DetProj
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.Mem.Col2.DetProj.valuation_eq_exp (w : HeightOneSpectrum (𝓞 E)) (k : Eˣ) :
    w.valuation E (k : E) = WithZero.exp (-ordF w k) := by sorry
