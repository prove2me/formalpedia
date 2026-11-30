-- Prove2me | solution 1 for Formalism.L2.Host.CharEx.localIdele_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:09:03.517449+00:00
-- url     : https://prove2.me/submissions/c7ba2792-9ba0-4156-9567-62eda6759ba2

import Definitions.hex_85.hex_89.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExGen
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a8.hex_f3.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExHost
import Theorems.hex_7f.hex_1f.Thm_Neutral_B1_localIdele_isSupportedAt
import Theorems.hex_13.hex_4c.Thm_Neutral_B1_localIdele_snd_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.L2.Host.CharEx
variable {L : Type} [Field L] [NumberField L]
namespace Formalism.L2.Host.CharEx
theorem _root_.solution {v : HeightOneSpectrum (𝓞 L)} {x : (v.adicCompletion L)ˣ} (hx : IsUnitAt v x) :
    localIdele L v x ∈ unitIdeles L := by
  show ∀ v' : HeightOneSpectrum (𝓞 L), Valued.v (((localIdele L v x : Ideles L) : AdeleRing (𝓞 L) L).2 v') = 1
  intro v'
  by_cases h : v' = v
  · subst h
    rw [localIdele_snd_self]
    exact hx
  · rw [(localIdele_isSupportedAt L v x).2 v' h]
    exact map_one _
end Formalism.L2.Host.CharEx
