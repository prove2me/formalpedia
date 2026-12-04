-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.resCharW_conjW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:18:04.123255+00:00
-- url     : https://prove2.me/submissions/b010e289-c955-4345-b8fb-e6cbd19cc75b

import Definitions.hex_3e.hex_05.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraF
import Definitions.hex_41.hex_f2.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmExtra
import Definitions.hex_5a.hex_89.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraH
import Definitions.hex_3d.hex_df.Def_Formalism_SharpRestriction_InertJacobiLevels_ExistsLatInst
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_68.hex_d7.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraFinal
import Theorems.hex_14.hex_a3.Thm_P2M_Formalism_BasicNotions_Examples__PlacesToy_mem_conjW_pow_c73c9fbba4a3
import Theorems.hex_dc.hex_9a.Thm_P2M_Formalism_BasicNotions_Examples__PlacesToy_prime_mem_unique_e91ad699f71a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.MainNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
namespace Formalism.MainNotions.Inhab
theorem _root_.solution {K : Type} [Field K] [NumberField K] [StarRing K] (w : HeightOneSpectrum (𝓞 K)) :
    PlacesToy.resCharW (PlacesToy.conjW w) = PlacesToy.resCharW w :=
  PlacesToy.prime_mem_unique (PlacesToy.conjW w) (PlacesToy.resCharW_prime _) (PlacesToy.resCharW_prime w)
    (PlacesToy.resCharW_mem _) (by
      have h := (PlacesToy.mem_conjW_pow w ((PlacesToy.resCharW w : ℕ) : 𝓞 K) 1).2 (by
        rw [map_natCast, pow_one]; exact PlacesToy.resCharW_mem w)
      rwa [pow_one] at h)
end Formalism.MainNotions.Inhab
