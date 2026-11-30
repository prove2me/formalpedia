-- Prove2me | Theorems.hex_2f.hex_98.Thm_GlobalTheory_Mean4O_Calc_top_add_ar_sub
-- name    : GlobalTheory.Mean4O.Calc.top_add_ar_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:07:48.589658+00:00
-- url     : https://prove2.me/theorems/2f984a3c-5374-532b-9a0b-0db54acf038a
-- title:
--   Calc: top add ar sub
-- statement:
--   The Calc construction uses the top add ar sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopDegreeDifferenceTelescoping.lean#L8-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopDegreeDifferenceTelescoping.lean#L8-L56

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_92.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyRegularityCauchyEstimate
import Definitions.hex_28.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeDifferenceTelescoping
import Theorems.hex_a4.hex_e7.Thm_GlobalTheory_Mean4O_top_add_ar_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O

theorem GlobalTheory.Mean4O.Calc.top_add_ar_sub {e : ℕ} (M : Man e) (K : Calc M) (v : K.V) (φ φ' : M.Fun) (hφ : M.Smooth φ)
    (hφ' : M.Smooth φ') :
    K.top (v + K.ar φ) - K.top (v + K.ar φ') = ∑ i ∈ Finset.range (e + 1),
      M.int (fun k : Fin e => K.c1 (if (k : ℕ) < i then v + K.ar φ else v + K.ar φ')) (φ - φ') := by sorry
