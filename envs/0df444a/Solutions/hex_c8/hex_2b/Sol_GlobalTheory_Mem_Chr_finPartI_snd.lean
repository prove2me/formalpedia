-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.finPartI_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:46:34.035533+00:00
-- url     : https://prove2.me/submissions/6b7a0e00-5675-47c8-ad45-022a59b8636d

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.Mem.Chr
theorem _root_.solution (a : Ideles L) : (finPartI L a : AdeleRing (𝓞 L) L).2 = (a : AdeleRing (𝓞 L) L).2 := rfl
end GlobalTheory.Mem.Chr
