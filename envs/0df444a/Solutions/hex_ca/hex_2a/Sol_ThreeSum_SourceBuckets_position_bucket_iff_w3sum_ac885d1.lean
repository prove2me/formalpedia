-- Prove2me | solution 1 for ThreeSum.SourceBuckets.position_bucket_iff_w3sum_ac885d1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T09:13:42.730864+00:00
-- url     : https://prove2.me/submissions/a1365546-afd9-457e-84aa-fa0e84b624c4

import Definitions.hex_13.hex_dd.Def_Submission_ThreeSum_LightHistogram
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Definitions.hex_b5.hex_14.Def_Submission_ThreeSum_SourceBuckets
import Theorems.hex_c9.hex_7d.Thm_ThreeSum_SourceBuckets_offset_zero
import Theorems.hex_04.hex_39.Thm_ThreeSum_SourceBuckets_offset_mono
import Theorems.hex_5f.hex_00.Thm_ThreeSum_SourceBuckets_position_start
import Theorems.hex_b7.hex_50.Thm_ThreeSum_SourceBuckets_position_end
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_a0.hex_5b.Thm_ThreeSum_LightHistogram_count_zero
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.LightHistogram.count_zero


attribute [local simp] ThreeSum.SourceBuckets.offset_zero

set_option autoImplicit false
open ThreeSum ThreeSum.SourceBuckets
open Finset LightHistogram
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
namespace ThreeSum.SourceBuckets
theorem _root_.solution {key : ℕ → ℕ} {N i r : ℕ} (hi : i < N) :
    offset key N r ≤ position key N i ∧ position key N i < offset key N (r+1) ↔ key i = r := by
  constructor
  · rintro ⟨ha,hb⟩
    rcases lt_trichotomy (key i) r with h | h | h
    · have he := (position_end hi).trans_le (offset_mono key N (show key i+1 ≤ r by omega))
      omega
    · exact h
    · have he := (offset_mono key N (show r+1 ≤ key i by omega)).trans (position_start key N i)
      omega
  · intro he
    have ha := position_start key N i
    have hb := position_end (key := key) hi
    simpa only [he] using And.intro ha hb
end ThreeSum.SourceBuckets
