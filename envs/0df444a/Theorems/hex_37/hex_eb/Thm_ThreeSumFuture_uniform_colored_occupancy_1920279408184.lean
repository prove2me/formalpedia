-- Prove2me | Theorems.hex_37.hex_eb.Thm_ThreeSumFuture_uniform_colored_occupancy_1920279408184
-- name    : ThreeSumFuture.uniform_colored_occupancy_1920279408184
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T08:42:10.516163+00:00
-- url     : https://prove2.me/theorems/37eba3bc-5d40-51d7-ab0b-b67f7c509af4
-- title:
--   Uniform computation of colored 3SUM target indicators below exponent 1.920279408184
-- statement:
--   In the existing deterministic five-argument Light calling convention, build one Boolean per requested target indicating whether it is a sum from the first two color classes. Preserve the caller memory prefix and return the signed target values with their indicators in two prescribed scratch arrays. The time exponent must be strictly below 1.920279408184 for every input of polynomially bounded integers and every coloring. The first three procedure slots are reserved for the caller, the report loop and its four-cell store.
-- source:
--   Original sufficient implementation obligation for the Prove2Me 3SUM frontier https://prove2.me/theorems/f98029a3-e8e7-5572-8594-9afb4763886b. The consuming physical report routine is https://prove2.me/theorems/4c190319-0273-58f2-9ba5-5c98ebeb8c01. The Light machine and global calling convention are due to the authors of the existing 3SUM baseline.

import Definitions.hex_73.hex_d8.Def_Submission_Weighted_Global_TernaryFastProgramResources
import Definitions.hex_00.hex_49.Def_Submission_Weighted_Global_TernaryFastProgramBudget
import Definitions.hex_c6.hex_03.Def_Submission_ThreeSum_LightArgumentTable
import Definitions.hex_41.hex_26.Def_ThreeSumFuture_GroupedMomentReport

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Light ThreeSum StageBounds
open ThreeSum.LightWeightedGlobalFastProgramProof (Receipt scanFree)

theorem ThreeSumFuture.uniform_colored_occupancy_1920279408184 :
    ∀ (κ : ℕ) (wrapper report : Stmt),
      ∃ (m b p K cutoff : ℕ) (P : Program) (need : ℕ → ℕ → Need) (time : ℕ → ℕ) (a : ℝ),
        0<m ∧ 1<WeightedGlobalCoverScale.outputSize m ∧ 1<b ∧ p.Prime ∧ PolyNeed need ∧
        1≤a ∧ a<((1.920279408184 : ℚ) : ℝ) ∧ PowerBound time a ∧
        (∀ n U, 5+(U+1)^2≤(need n U).word ∧ 1+6*n≤(need n U).cells ∧ 2≤(need n U).depth) ∧
        P[0]?=some wrapper ∧ P[1]?=some report ∧ P[2]?=some (LightArgumentTable.stores 0 4) ∧
        let M := WeightedGlobalCoverScale.outputSize m
        ∀ [Fact p.Prime] {lim : Limits} {n src free : ℕ} (x : Fin n → ℤ) (mem : ℕ → ℤ),
          cutoff≤n → 0<n → src+n≤free → Seg mem src (List.ofFn x) →
          (∀ i, |x i|≤((n^κ : ℕ):ℤ)) →
          ∀ c<p^(LightWeightedGlobalDimensions.dim M b p K n (n^κ)),
          ∀ initialized, Receipt M b p K κ n free c mem initialized →
          ∀ (i : ℕ) (hi : i<ColorParameters.count (LightColorParametersCosts.width n))
            (input : ℕ → ℤ),
          let fields := scanFree M b p K κ n free
          let dst := fields+6
          let par := ColorParameters.parameter hi
          let xs := ColorClassLists.classList par x 0 1
          let ys := ColorClassLists.classList par x 1 1
          let zs := ColorClassLists.classList par x 2 (-1)
          Kept initialized input fields → Seg input fields (ColorParameters.fields par) →
          ∀ depth, (need n (n^κ)).Ok lim dst depth →
          Meets lim P 3 (depth+1)
            [src,n,LightWeightedGlobalGlobalPrelude.params free,fields,dst] input (time n)
            (fun len out => len=(zs.length:ℤ) ∧ Kept input out fields ∧
              ∀ j : Fin zs.length, out (dst+1+4*n+j.val)=zs.get j ∧
                (out (dst+1+5*n+j.val)=0 ∨ out (dst+1+5*n+j.val)=1) ∧
                (out (dst+1+5*n+j.val)=1 ↔
                  ThreeSumFuture.GroupedMomentReport.pairHit xs ys (zs.get j))) := by sorry
