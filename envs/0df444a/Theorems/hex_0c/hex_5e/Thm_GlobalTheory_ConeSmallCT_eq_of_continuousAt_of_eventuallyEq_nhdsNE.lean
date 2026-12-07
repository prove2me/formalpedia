-- Prove2me | Theorems.hex_0c.hex_5e.Thm_GlobalTheory_ConeSmallCT_eq_of_continuousAt_of_eventuallyEq_nhdsNE
-- name    : GlobalTheory.ConeSmallCT.eq_of_continuousAt_of_eventuallyEq_nhdsNE
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:05:36.475251+00:00
-- url     : https://prove2.me/theorems/0c5e42ff-d0e0-57a5-9555-77533dcc6243
-- title:
--   Cone Small CT: eq of continuous At of eventually Eq nhds NE
-- statement:
--   The Cone Small CT construction uses the eq of continuous At of eventually Eq nhds NE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinMeromorphicContinuation.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinMeromorphicContinuation.lean#L16-L19

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_f3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTopSmul
import Definitions.hex_40.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinMeromorphicContinuation
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConeSmallCT

theorem GlobalTheory.ConeSmallCT.eq_of_continuousAt_of_eventuallyEq_nhdsNE {f h : ℂ → ℂ} {s : ℂ} (hf : ContinuousAt f s)
    (hh : ContinuousAt h s) (he : ∀ᶠ z in 𝓝[≠] s, f z = h z) : f s = h s := by sorry
