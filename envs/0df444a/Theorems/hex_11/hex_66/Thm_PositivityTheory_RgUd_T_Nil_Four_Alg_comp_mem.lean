-- Prove2me | Theorems.hex_11.hex_66.Thm_PositivityTheory_RgUd_T_Nil_Four_Alg_comp_mem
-- name    : PositivityTheory.RgUd.T.Nil.Four.Alg.comp_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:35:19.704519+00:00
-- url     : https://prove2.me/theorems/1166a808-6dea-5b04-a854-828e0395a9b8
-- title:
--   Alg: comp mem
-- statement:
--   The Alg construction uses the comp mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/FourierTransforms/TraceEqZeroOfQZ.lean#L156-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/FourierTransforms/TraceEqZeroOfQZ.lean#L156-L158

import Definitions.hex_28.hex_9a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_IsSemisimpleRing
import Definitions.hex_83.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_ContinuousQZ
import Definitions.hex_a0.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_TraceEqZeroOfQZ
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
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Four PositivityTheory.RgUd.T.Nil.Four.Alg
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Four
variable {k : Type} [Field k] {n : ℕ}
variable [CharZero k]
variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [CharZero k]

theorem PositivityTheory.RgUd.T.Nil.Four.Alg.comp_mem {f : Sp k n → ℂ} (hf : f ∈ supportedIn (Set.univ : Set (Sp k n))) (e : Sp k n ≃ₜ Sp k n) :
    (fun q => f (e q)) ∈ supportedIn (Set.univ : Set (Sp k n)) := by sorry
