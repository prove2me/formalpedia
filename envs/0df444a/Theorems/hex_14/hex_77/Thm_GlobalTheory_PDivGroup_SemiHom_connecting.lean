-- Prove2me | Theorems.hex_14.hex_77.Thm_GlobalTheory_PDivGroup_SemiHom_connecting
-- name    : GlobalTheory.PDivGroup.SemiHom.connecting
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:12:42.960872+00:00
-- url     : https://prove2.me/theorems/14778624-2986-5480-a9e3-88403620d26b
-- title:
--   Semi Hom: connecting
-- statement:
--   The Semi Hom construction uses the connecting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CobOneEqZeroOfConnecting.lean#L175-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CobOneEqZeroOfConnecting.lean#L175-L189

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

theorem GlobalTheory.PDivGroup.SemiHom.connecting {σ : R →+* R'} {G' : PDivGroup p R'} (s : SemiHom σ G' G)
    {x : G.VecExt} {b : G.A 1} (h : (∃ (c : G.cocycles) (B : G.funs), Submodule.Quotient.mk c = x ∧
      G.cob B = cocyclesMap ((p : ℤ_[p]) • 𝟙 G) c ∧ Coalgebra.counit (R := R) b = 0 ∧ B.1 1 = b)) :
    (∃ (c : G'.cocycles) (B : G'.funs), Submodule.Quotient.mk c = s.vecExt x ∧
      G'.cob B = cocyclesMap ((p : ℤ_[p]) • 𝟙 G') c ∧ Coalgebra.counit (R := R') (s.app 1 b) = 0 ∧ B.1 1 = (s.app 1 b)) := by sorry
