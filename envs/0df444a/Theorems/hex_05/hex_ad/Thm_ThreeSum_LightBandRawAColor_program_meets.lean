-- Prove2me | Theorems.hex_05.hex_ad.Thm_ThreeSum_LightBandRawAColor_program_meets
-- name    : ThreeSum.LightBandRawAColor.program_meets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T12:53:14.267173+00:00
-- url     : https://prove2.me/theorems/05adc2e7-9f9f-4bac-af89-4744ac9c3ff5
-- title:
--   Light Band Raw AColor: program meets
-- statement:
--   The Light Band Raw AColor construction uses the program meets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightBandRawAColor.lean#L218-L239
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightBandRawAColor.lean#L218-L239

import Definitions.hex_76.hex_b1.Def_Submission_ThreeSum_LightColorBands
import Definitions.hex_34.hex_0d.Def_Submission_ThreeSum_LightBandRawACatalog
import Definitions.hex_3f.hex_02.Def_Submission_ThreeSum_BandRawAOriginal
import Definitions.hex_62.hex_f7.Def_Submission_ThreeSum_LightBandRawAColor
import Theorems.hex_37.hex_5b.Thm_ThreeSum_LightBandCandidates_program_meets
import Theorems.hex_f4.hex_62.Thm_ThreeSum_LightBandEnumeration_program_meets
import Theorems.hex_e2.hex_ad.Thm_ThreeSum_LightBandLookup_program_meets
import Theorems.hex_f6.hex_bf.Thm_ThreeSum_LightBandPartition_program_meets
import Theorems.hex_e7.hex_70.Thm_ThreeSum_LightBandPreprocessing_program_meets
import Theorems.hex_87.hex_1c.Thm_ThreeSum_LightBandRawACatalog_program_meets
import Theorems.hex_30.hex_05.Thm_ThreeSum_LightBandRawA_program_meets
import Theorems.hex_0c.hex_34.Thm_ThreeSum_LightBlockCoefficients_program_meets
import Theorems.hex_4c.hex_1a.Thm_ThreeSum_LightBooleanDot_program_meets
import Theorems.hex_a3.hex_0c.Thm_ThreeSum_LightCapacity_program_meets
import Theorems.hex_f4.hex_98.Thm_ThreeSum_LightClassFilter_program_meets
import Theorems.hex_09.hex_ec.Thm_ThreeSum_LightColorArray_program_meets
import Theorems.hex_44.hex_84.Thm_ThreeSum_LightColorBands_program_meets
import Theorems.hex_94.hex_eb.Thm_ThreeSum_LightColorClasses_program_meets
import Theorems.hex_47.hex_ce.Thm_ThreeSum_LightColorIndex_program_meets
import Theorems.hex_a3.hex_ec.Thm_ThreeSum_LightCyclic_program_meets
import Theorems.hex_ee.hex_ed.Thm_ThreeSum_LightHeaderBands_program_meets
import Theorems.hex_a2.hex_25.Thm_ThreeSum_LightKaratsuba_program_meets
import Theorems.hex_1b.hex_b8.Thm_ThreeSum_LightLookupSum_program_meets
import Theorems.hex_71.hex_2d.Thm_ThreeSum_LightMaskBits_program_meets
import Theorems.hex_8c.hex_ca.Thm_ThreeSum_LightMaskErase_program_meets
import Theorems.hex_25.hex_f6.Thm_ThreeSum_LightMaskHashes_program_meets
import Theorems.hex_1a.hex_45.Thm_ThreeSum_LightModuloCounts_program_meets
import Theorems.hex_1b.hex_1e.Thm_ThreeSum_LightNormalize_program_meets
import Theorems.hex_11.hex_fd.Thm_ThreeSum_LightOneHot_program_meets
import Theorems.hex_aa.hex_aa.Thm_ThreeSum_LightPrimeChain_program_meets
import Theorems.hex_62.hex_fa.Thm_ThreeSum_LightPrimeMinimum_program_meets
import Theorems.hex_0e.hex_35.Thm_ThreeSum_LightResidueHistogram_program_meets
import Theorems.hex_fa.hex_7e.Thm_ThreeSum_LightScaleArray_program_meets
import Theorems.hex_7f.hex_c0.Thm_ThreeSum_LightSmallDivide_program_meets
import Theorems.hex_f9.hex_b7.Thm_ThreeSum_LightSortedBands_program_meets
import Theorems.hex_33.hex_3b.Thm_ThreeSum_LightWeightedScore_program_meets

set_option autoImplicit false
open ThreeSum ThreeSum.LightBandRawAColor
open Light BandPartition BandCandidateRows BandRawA ColorClassLists
set_option maxHeartbeats 2400000
set_option maxRecDepth 11000
variable {lim : Limits} {P : Program} {d : ℕ}

theorem ThreeSum.LightBandRawAColor.program_meets
    {src n W colors dst0 dst1 dst2 g av ae bv be cv ce work rec vals U : ℕ}
    {μ : ℕ → ℤ} (p : Coloring.Parameter W) (x : Fin n → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hn : n ≤ 2^W) (hg : 0 < g)
    (hsrc : src+n ≤ colors) (hcolors : colors+n ≤ dst0)
    (h0 : dst0+n+1 ≤ dst1) (h1 : dst1+n+1 ≤ dst2) (h2 : dst2+n+1 ≤ av)
    (hav : av+n ≤ ae) (hae : ae+2+2*n ≤ bv)
    (hbv : bv+n ≤ be) (hbe : be+2+2*n ≤ cv)
    (hcv : cv+n ≤ ce) (hce : ce+2+2*n ≤ work)
    (htable : work+ColorBandBounds.count n g ≤ rec)
    (hrec : rec+4*ColorBandBounds.count n g ≤ vals)
    (hspace : space work vals W n g ≤ lim.space)
    (hword : (word W n g U : ℤ) ≤ lim.word) (hd : d+depth W n g ≤ lim.depth)
    (hread : Seg μ src (List.ofFn x)) (hbound : ∀ i, |x i| ≤ (U : ℤ)) :
    Meets lim program 43 d [src,n,W,p.1.1.val,p.1.2.val,(p.2 (false,false)).val,
      (p.2 (false,true)).val,(p.2 (true,false)).val,(p.2 (true,true)).val,
      colors,dst0,dst1,dst2,g,av,ae,bv,be,cv,ce,work,rec,vals] μ (time W n g)
      (fun r ν => Output ν av ae bv be cv ce work rec vals g hg
        (classList p x 0 1) (classList p x 1 1) (classList p x 2 (-1)) r ∧
          Kept μ ν colors) := by sorry
