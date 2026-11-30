-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.adelicChar_finiteAdeleInr_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:03:19.035424+00:00
-- url     : https://prove2.me/submissions/d34717e0-a34b-4aa9-bbf5-ec76765f7123

import Mathlib
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_13.hex_f1.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Series
import Theorems.hex_be.hex_4b.Thm_GroundTheory_Global_adelicChar_algebraMap
import Theorems.hex_c0.hex_de.Thm_GroundTheory_Global_adelicChar_infinite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain
open scoped NumberField.AdeleRing FourierTransform
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution (q : K) :
    GroundTheory.Global.adelicChar K
      (GroundTheory.Global.finiteAdeleInr (algebraMap K (FiniteAdeleRing (𝓞 K) K) q)) =
      𝐞 (Algebra.trace ℚ K q : ℝ) := by
  have e : GroundTheory.Global.finiteAdeleInr (algebraMap K (FiniteAdeleRing (𝓞 K) K) q) =
      algebraMap K 𝔸[K] q + GroundTheory.Global.infiniteAdeleInl (-algebraMap K (InfiniteAdeleRing K) q) := by
    refine Prod.ext (α := InfiniteAdeleRing K) (β := FiniteAdeleRing (𝓞 K) K) ?_ ?_
    · show (0 : InfiniteAdeleRing K) = algebraMap K (InfiniteAdeleRing K) q +
        -algebraMap K (InfiniteAdeleRing K) q
      rw [add_neg_cancel]
    · show algebraMap K (FiniteAdeleRing (𝓞 K) K) q = algebraMap K (FiniteAdeleRing (𝓞 K) K) q + 0
      rw [add_zero]
  rw [e, AddChar.map_add_eq_mul, GroundTheory.Global.adelicChar_algebraMap, one_mul]
  have := GroundTheory.Global.adelicChar_infinite (K := K) (-algebraMap K (InfiniteAdeleRing K) q)
  rw [map_neg (GroundTheory.Global.infiniteTrace K), neg_neg, GroundTheory.Global.infiniteTrace_algebraMap] at this
  exact this
end GroundTheory.Automorphic.FourierWhittaker
