-- Prove2me | Theorems.hex_12.hex_1f.Thm_GlobalTheory_BesProj_embA_mem_goodSub
-- name    : GlobalTheory.BesProj.embA_mem_goodSub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T20:49:38.861678+00:00
-- url     : https://prove2.me/theorems/121fdc3a-215a-5fb0-89a0-0a8a615f5044
-- title:
--   Bes Proj: emb A mem good Sub
-- statement:
--   The Bes Proj construction uses the emb A mem good Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselFlagStabilizerAnisotropicBlockExists.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselFlagStabilizerAnisotropicBlockExists.lean#L111-L113

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselFlagStabilizerAnisotropicBlockExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.BesProj
variable {D : D7} {S S₀ A L : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (o : OrthDec S₀ A L)

theorem GlobalTheory.BesProj.embA_mem_goodSub (h : GA D A) : embA d o h ∈ goodSub d o ⊤ := by sorry
