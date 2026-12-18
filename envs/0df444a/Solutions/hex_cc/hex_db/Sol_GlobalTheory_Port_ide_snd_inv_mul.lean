-- Prove2me | solution 1 for GlobalTheory.Port.ide_snd_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T23:21:21.948269+00:00
-- url     : https://prove2.me/submissions/72e130c7-dbee-4712-902d-2c2a0c63e2c1

import Mathlib
import Definitions.hex_c3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MemberChainFormsLevelPrimeEqMember
import Definitions.hex_59.hex_0f.Def_Formalism_LocalToGlobal_UnitaryNorms_CharRat
import Definitions.hex_1f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypTwA
import Definitions.hex_c0.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypChi
import Definitions.hex_03.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnifPow
import Theorems.hex_75.hex_d3.Thm_GlobalTheory_Port_ide_snd_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Port
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChartsLv
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.Port
theorem _root_.solution (a : Ideles L) (v : HeightOneSpectrum (𝓞 L)) :
    ((a⁻¹ : Ideles L) : AdeleRing (𝓞 L) L).2 v * (a : AdeleRing (𝓞 L) L).2 v = 1 := by
  rw [← ide_snd_mul, inv_mul_cancel]
  rfl
end GlobalTheory.Port
