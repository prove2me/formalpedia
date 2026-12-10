-- Prove2me | solution 1 for GlobalTheory.CoefSupp.dot_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T06:07:59.855485+00:00
-- url     : https://prove2.me/submissions/4355211a-cfc5-46cd-a90a-c8f8f86c033e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFixedBySmallHeisenbergLattice
import Definitions.hex_97.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAnnihilatorOpenSubgroupFiniteAdeles
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_87.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactSupportPartialFourierIntegral
import Theorems.hex_32.hex_fa.Thm_GlobalTheory_CoefSupp_dot_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.WeilM GlobalTheory.AdelicU Filter Topology
open IsDedekindDomain
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.CoefSupp
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.CoefSupp
theorem _root_.solution (a : κ → Af F) (z : κ → AF F) :
    z ⬝ᵥ (fun i => pairA F 0 (a i)) = pairA F 0 ((fun i => (z i).2) ⬝ᵥ a) := by
  rw [dotProduct_comm]; exact dot_left a z
end GlobalTheory.CoefSupp
