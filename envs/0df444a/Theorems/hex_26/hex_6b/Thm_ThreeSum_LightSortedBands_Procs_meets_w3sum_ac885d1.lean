-- Prove2me | Theorems.hex_26.hex_6b.Thm_ThreeSum_LightSortedBands_Procs_meets_w3sum_ac885d1
-- name    : ThreeSum.LightSortedBands.Procs.meets_w3sum_ac885d1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T11:50:09.86645+00:00
-- url     : https://prove2.me/theorems/266bde1a-92f7-4e04-88bc-205d04d31930
-- title:
--   Procs: meets
-- statement:
--   The Procs construction uses the meets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightSortedBands.lean#L63-L130
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightSortedBands.lean#L63-L130

import Definitions.hex_f5.hex_e3.Def_Submission_ThreeSum_LightNormalize
import Definitions.hex_f1.hex_97.Def_Submission_ThreeSum_LightBandPartition
import Definitions.hex_8a.hex_8e.Def_Submission_ThreeSum_LightBandEnumeration
import Definitions.hex_6f.hex_1c.Def_Submission_ThreeSum_LightSortedBands
import Definitions.hex_f8.hex_33.Def_WeightedCache3SUM_Alias_4c62aff33317338c
import Definitions.hex_1a.hex_d1.Def_WeightedCache3SUM_Alias_d9563e39a04084e5
import Definitions.hex_4a.hex_dd.Def_WeightedCache3SUM_Alias_fecb00c51dea7534
import Definitions.hex_46.hex_70.Def_WeightedCache3SUM_Alias_f2e191e7f7b92ebc
import Definitions.hex_d9.hex_23.Def_WeightedCache3SUM_Alias_cd0e44d57dc54f82
import Definitions.hex_70.hex_43.Def_WeightedCache3SUM_Alias_54cf43efc96d8adf
import Definitions.hex_11.hex_f0.Def_WeightedCache3SUM_Alias_d98593d0ef804094
import Definitions.hex_04.hex_19.Def_WeightedCache3SUM_Alias_73246870e6a638ab

set_option autoImplicit false
open ThreeSum ThreeSum.LightSortedBands
open Light ThreeSum.BandPartition
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
variable {lim : Limits} {P : Program}

theorem ThreeSum.LightSortedBands.Procs.meets_w3sum_ac885d1 {pMain src values endpoints work g d : ℕ}
    {μ : ℕ → ℤ} {original : List ℤ} (R : Procs P pMain)
    (hw : (lim.space : ℤ) ≤ lim.word) (hg : 0 < g)
    (hsrc : src+original.length ≤ values) (hvalues : values+original.length ≤ endpoints)
    (hendpoints : endpoints+2+2*original.length ≤ work)
    (hspace : space work original.length ≤ lim.space)
    (hword : ((original.length+g+2 : ℕ) : ℤ) ≤ lim.word)
    (hd : d+original.length+Nat.clog 2 original.length+3 ≤ lim.depth)
    (hread : Seg μ src original) :
    Meets lim P pMain d [src,original.length,g,values,endpoints,work] μ (time original.length)
      (fun r μ' => r = μ' (endpoints+1) ∧ Prepared μ' values endpoints g original ∧
        ∀ a, a < work → (a < src ∨ src+original.length ≤ a) →
          (a < values ∨ values+original.length ≤ a) →
          (a < endpoints ∨ endpoints+2+2*original.length ≤ a) → μ' a = μ a) := by sorry
