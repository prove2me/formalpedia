-- Prove2me | solution 1 for GlobalTheory.PDivGroup.rigToLie_rigExtMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:55:43.652988+00:00
-- url     : https://prove2.me/submissions/8462da5e-47e0-40a3-b3a2-ac2f82a03ccc

import Mathlib
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_14.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BialgebraPullbackTwoConvMulSymmetricCocycleStatement
import Definitions.hex_c7.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullbackMulPOfPTorsionInvariantStatement
import Definitions.hex_05.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoboundaryTranslationInvariantPTorsionStatement
import Definitions.hex_aa.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSymmetricCocyclesOfPullbackMulPStatement
import Definitions.hex_60.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionAdditiveFnPDivGroupStatement
import Definitions.hex_59.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivCocycleMemRangeCobOfPullbackMulPStatement
import Definitions.hex_36.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFunctionCartierDualTangentBijectiveStatement
import Definitions.hex_92.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeBijectiveOfPEqZeroStatement
import Definitions.hex_2c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFunctionsFlatBaseChangeBijectiveStatement
import Definitions.hex_8a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveSemilinearLiftBaseChangeBijectiveStatement
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Theorems.hex_57.hex_5a.Thm_GlobalTheory_PDivGroup_extChar_vecExtMap
import Theorems.hex_df.hex_d8.Thm_GlobalTheory_PDivGroup_primLie_naturality
import Theorems.hex_a9.hex_e8.Thm_GlobalTheory_PDivGroup_rigToLie_apply
import Theorems.hex_a4.hex_d2.Thm_GlobalTheory_PDivGroup_rigToExt_rigExtMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra CategoryTheory WithConv
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {G H : PDivGroup p R}
variable [Fact p.Prime] (G)
variable {G}
variable (G)
variable {G}
namespace GlobalTheory.PDivGroup
theorem _root_.solution (hp : (p : R) = 0) (f : G ⟶ H) (x : H.RigExt) :
    G.rigToLie hp (rigExtMap f x) = lieMap H.dual G.dual (dualHom G H f) (H.rigToLie hp x) := by
  rw [rigToLie_apply, rigToExt_rigExtMap]
  exact primLie_naturality f _ _ (extChar_vecExtMap hp f _)
end GlobalTheory.PDivGroup
