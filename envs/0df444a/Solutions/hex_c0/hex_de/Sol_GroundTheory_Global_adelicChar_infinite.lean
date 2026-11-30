-- Prove2me | solution 1 for GroundTheory.Global.adelicChar_infinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:21:39.119228+00:00
-- url     : https://prove2.me/submissions/8a2338a7-1ea1-47af-aff4-5b103fec57c3

import Mathlib
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_45.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InfiniteTraceAlgebraMap
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Theorems.hex_3e.hex_b7.Thm_GroundTheory_Global_mem_invDifferentAdeles
import Theorems.hex_98.hex_17.Thm_GroundTheory_Global_adelicChar_of_mem_invDifferentAdeles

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
theorem _root_.solution (x : InfiniteAdeleRing K) :
    adelicChar K ((x, 0) : InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K) =
      𝐞 (-infiniteTrace K x) :=
  adelicChar_of_mem_invDifferentAdeles (mem_invDifferentAdeles.mpr (zero_mem _))
end GroundTheory.Global
