-- Prove2me | Theorems.hex_0c.hex_e9.Thm_UpperTheory_V_Z_Kato_Nb_TrConj_slU_mul
-- name    : UpperTheory.V.Z.Kato.Nb.TrConj.slU_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T15:49:12.878526+00:00
-- url     : https://prove2.me/theorems/0ce9fed1-3e09-5eef-80cd-b31898edf44f
-- title:
--   Tr Conj: sl U mul
-- statement:
--   The Tr Conj construction uses the sl U mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/EulerFactorBounds/TrConj.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/EulerFactorBounds/TrConj.lean#L29-L33

import Definitions.hex_36.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_WkTopEq
import Definitions.hex_46.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftSL
import Definitions.hex_0c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSymplecticBasisToMatrixOffDiagDvd
import Definitions.hex_21.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_TrConj
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix Classical
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.Nb UpperTheory.V.Z.Kato.Nb.TrConj
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem UpperTheory.V.Z.Kato.Nb.TrConj.slU_mul (X : Tower Ω ε) (γ γ' : SL(2, ℤ)) (a : X.Kˣ) :
    slU X (ofSL (γ * γ')) a = slU X (ofSL γ') (slU X (ofSL γ) a) := by sorry
