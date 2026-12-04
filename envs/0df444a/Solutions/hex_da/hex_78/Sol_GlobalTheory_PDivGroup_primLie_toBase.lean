-- Prove2me | solution 1 for GlobalTheory.PDivGroup.primLie_toBase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:46:37.621202+00:00
-- url     : https://prove2.me/submissions/7032a5fa-b83a-48a3-8689-bbf70ece6242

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
import Theorems.hex_b5.hex_b2.Thm_GlobalTheory_PDivGroup_SemiHom_primLie_prim
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_cc.hex_96.Thm_GlobalTheory_PDivGroup_SemiHom_omega_omega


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
variable (G)
namespace GlobalTheory.PDivGroup
theorem _root_.solution [Algebra R R'] (b : LinearMap.ker (cobOne R (G.A 1))) (w : G.dual.omega) :
    (G.baseChange R').primLie (((G.toBase R').app 1).prim b)
      (omegaMap _ _ (PerfdLat.dualBaseChange R' G).hom ((G.dual.toBase R').omega w)) =
      algebraMap R R' (G.primLie b w) := by
  let t := (semiHomEquiv G.dual (G.baseChange R').dual).symm (PerfdLat.dualBaseChange R' G).hom
  let s : SemiHom (algebraMap R R') (G.baseChange R').dual G.dual := t
  rw [← SemiHom.ofHom_omega, (G.dual.toBase R').omega_omega _ s fun _ _ => rfl]
  refine SemiHom.primLie_prim _ s (fun φ a => ?_) b w
  refine (CartierDual.baseChange_tmul_tmul R' 1 1 φ a).trans ?_
  rw [mul_one, Algebra.algebraMap_eq_smul_one]
end GlobalTheory.PDivGroup
