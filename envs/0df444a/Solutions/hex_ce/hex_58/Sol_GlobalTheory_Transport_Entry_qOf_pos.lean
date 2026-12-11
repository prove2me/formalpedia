-- Prove2me | solution 1 for GlobalTheory.Transport.Entry.qOf_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:07:21.952964+00:00
-- url     : https://prove2.me/submissions/1b20545b-1a5c-4815-b7b7-0757699b8eaf

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_6a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CongAt
import Definitions.hex_29.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartReadsAtClassGL
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Definitions.hex_2e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CongruentOneMemStepLevelLevelCharEqOne
import Definitions.hex_d8.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalCharDetEqOneOfCongrOneModPow
import Definitions.hex_27.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsInvOfNear
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Transport GlobalTheory.Transport.Entry
open NumberField IsDedekindDomain Matrix
open Formalism.L2.Col Formalism.L2.DIV Formalism.BasicNotions Formalism.UG GlobalTheory.Mem.Col2
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E] {hc : CMData F E} {a b : ℕ}
  {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
omit [StarRing E]
namespace GlobalTheory.Transport.Entry
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) : 0 < qOf P :=
  Nat.pos_of_ne_zero fun h0 => P.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
end GlobalTheory.Transport.Entry
