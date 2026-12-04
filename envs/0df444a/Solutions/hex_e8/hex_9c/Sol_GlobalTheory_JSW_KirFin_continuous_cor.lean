-- Prove2me | solution 1 for GlobalTheory.JSW.KirFin.continuous_cor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:31:25.66879+00:00
-- url     : https://prove2.me/submissions/8e6b1d8a-608c-4de0-bbf1-4fdd4e3930bd

import Mathlib
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_49.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqOnMirabolicFin
import Theorems.hex_23.hex_7f.Thm_GlobalTheory_JSW_KirFin_isEmbedding_coe
import Theorems.hex_e0.hex_63.Thm_GlobalTheory_JSW_KirFin_continuous_mirM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology GlobalTheory.SmGL GlobalTheory.Whittaker
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.KirFin
variable {F : Type} [NormedField F]
variable {m : ℕ}
namespace GlobalTheory.JSW.KirFin
theorem _root_.solution : Continuous (cor : GL (Fin m) F → _) :=
  isEmbedding_coe.continuous_iff.2 (continuous_mirM Units.continuous_val continuous_const)
end GlobalTheory.JSW.KirFin
