-- Prove2me | Theorems.hex_1b.hex_1a.Thm_GlobalTheory_EvAdm_norm_natCast_lt_one_of_dvd
-- name    : GlobalTheory.EvAdm.norm_natCast_lt_one_of_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:31:21.360947+00:00
-- url     : https://prove2.me/theorems/1b1afe8e-be03-59bc-b2c0-cb06f3aeb816
-- title:
--   Ev Adm: norm nat Cast lt one of dvd
-- statement:
--   The Ev Adm construction uses the norm nat Cast lt one of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsScaledIntegralFiniteAdelePointsSubsetNhds.lean#L12-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsScaledIntegralFiniteAdelePointsSubsetNhds.lean#L12-L26

import Mathlib
import Definitions.hex_a4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenScaledInt
import Definitions.hex_05.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScaledIntegralFiniteAdelePointsSubsetNhds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.EvAdm
noncomputable section
open GlobalTheory GlobalTheory.EvAdm

theorem GlobalTheory.EvAdm.norm_natCast_lt_one_of_dvd (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (c : ℕ) (hc : Ideal.absNorm v.asIdeal ∣ c) :
    ‖(c : v.adicCompletion F)‖ < 1 := by sorry
