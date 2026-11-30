-- Prove2me | solution 1 for GroundTheory.Global.adelicChar_algebraMap_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:58:54.15764+00:00
-- url     : https://prove2.me/submissions/e8aeef52-9e4c-4645-9796-cf10155e92b9

import Mathlib
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_45.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InfiniteTraceAlgebraMap
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Theorems.hex_3e.hex_b7.Thm_GroundTheory_Global_mem_invDifferentAdeles
import Theorems.hex_0e.hex_54.Thm_GroundTheory_Global_adelicChar_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform nonZeroDivisors
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}
namespace GroundTheory.Global
theorem _root_.solution (a : K) {y : 𝔸[K]} (hy : y ∈ invDifferentAdeles K) :
    adelicChar K (algebraMap K 𝔸[K] a + y) = 𝐞 (-infiniteTrace K y.1) := by
  rw [adelicChar_eq (k := a)]
  · congr 3
    show algebraMap K (InfiniteAdeleRing K) a + y.1 - algebraMap K _ a = y.1
    abel
  · show algebraMap K (FiniteAdeleRing (𝓞 K) K) a + y.2 - algebraMap K _ a ∈ _
    rw [add_sub_cancel_left]
    exact mem_invDifferentAdeles.mp hy
end GroundTheory.Global
