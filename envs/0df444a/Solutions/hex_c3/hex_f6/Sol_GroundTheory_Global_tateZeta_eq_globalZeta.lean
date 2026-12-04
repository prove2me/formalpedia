-- Prove2me | solution 1 for GroundTheory.Global.tateZeta_eq_globalZeta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:26:31.178538+00:00
-- url     : https://prove2.me/submissions/e0712863-65b5-4a5c-ac4f-18e306338b5c

import Mathlib
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
import Definitions.hex_02.hex_0e.Def_GroundTheory_GlobalFields_TateThesis_TateMain
import Theorems.hex_64.hex_67.Thm_GroundTheory_Global_tateZetaAt_eq_globalZeta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory Complex
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace GroundTheory.Global
theorem _root_.solution {F : 𝔸[K] → ℂ} (hF : F ∈ schwartzBruhat K) (χ : HeckeCharacter K)
    {s : ℂ} (hs : 1 < s.re) : tateZeta F χ s = globalZeta F χ s :=
  tateZetaAt_eq_globalZeta (Classical.arbitrary _) hF χ hs
end GroundTheory.Global
