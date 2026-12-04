-- Prove2me | solution 1 for GlobalTheory.PDiv.SemiBialgHom.map_mulBy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:04:06.39617+00:00
-- url     : https://prove2.me/submissions/4ade7f9c-a8ef-4de4-84bb-ac0774a7162e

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
import Theorems.hex_04.hex_37.Thm_GlobalTheory_PDiv_comp_mulBy_pts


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
open GlobalTheory.PDiv
namespace GlobalTheory.PDiv
namespace SemiBialgHom
theorem _root_.solution {R R' A A' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'}
    [CommRing A] [Bialgebra R A] [CommRing A'] [Bialgebra R' A'] [IsCocomm R A] [IsCocomm R' A']
    (f : SemiBialgHom σ A A') (k : ℕ) (a : A) : f (mulBy R A k a) = mulBy R' A' k (f a) := by
  letI : Algebra R A' := ((algebraMap R' A').comp σ).toAlgebra
  have h := map_pow (f.pts A' fun _ => rfl) (toConv (AlgHom.id R' A')) k
  have h1 := DFunLike.congr_fun (congrArg ofConv h) a
  have h2 := DFunLike.congr_fun
    (comp_mulBy_pts (f.pts A' (fun _ => rfl) (toConv (AlgHom.id R' A'))).ofConv k) a
  have h3 := DFunLike.congr_fun (comp_mulBy_pts (AlgHom.id R' A') k) (f a)
  exact h2.trans (h1.symm.trans h3.symm)
end SemiBialgHom
end GlobalTheory.PDiv
