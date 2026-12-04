-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.sd0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:49:46.252144+00:00
-- url     : https://prove2.me/submissions/2958c783-7aea-4c9f-a254-b4d6837a1fcc

import Definitions.hex_30.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_Reduction
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_f4.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RelDet
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_97.hex_7a.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_NormOneUnitIdealAlt
import Theorems.hex_cb.hex_25.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_stdL_isSD


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.MainNotions Formalism.L2.Th1.H
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Ker.Base D cc δ)
namespace Formalism.L2.PairingIndexBounds.Eq
theorem _root_.solution (N : ℕ) : SD D (StandardLatticesGL3.stdL D N) := Formalism.MainNotions.GlobalTheoryTheory.Inhab.stdL_isSD D N
end Formalism.L2.PairingIndexBounds.Eq
