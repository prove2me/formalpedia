-- Prove2me | Theorems.hex_12.hex_74.Thm_GlobalTheory_Mem_Top_TwChar_exists_exponent
-- name    : GlobalTheory.Mem.Top.TwChar.exists_exponent
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:54:08.514872+00:00
-- url     : https://prove2.me/theorems/1274ee68-cdb3-5f3a-a083-16315ef7035b
-- title:
--   Tw Char: exists exponent
-- statement:
--   The Tw Char construction uses the exists exponent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NotMemSqOfRamificationIdx.lean#L49-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NotMemSqOfRamificationIdx.lean#L49-L68

import Mathlib
import Definitions.hex_4f.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmbientBaseHeq
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_ff.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToMapSurj
import Definitions.hex_e3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupTiedOfMuIs
import Definitions.hex_74.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedPlaceIndexMemFirstPairOfCompatibleChoice
import Definitions.hex_6e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupTiedOfMuIsW
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_f2.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationPowSubPowLt
import Definitions.hex_0e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemSqOfRamificationIdx
import Theorems.hex_31.hex_bb.Thm_GlobalTheory_Mem_PsiExist_exists_exponent
import Theorems.hex_ff.hex_bb.Thm_GlobalTheory_NormOneChar_exists_exponent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain
open Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.GalToHecke
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.TwChar
attribute [local instance 10000] torsionFree_field
variable {O : Type} [CommRing O] [IsDomain O] {n : ℕ}
variable {Γ : Type} [Group Γ]
variable (ι : rootsOfUnity n O ≃* rootsOfUnity n ℂ) (ψ : Γ →* Oˣ) (h : ∀ g, ψ g ∈ rootsOfUnity n O)

theorem GlobalTheory.Mem.Top.TwChar.exists_exponent [NeZero n] {ζ : O} (hζ : IsPrimitiveRoot ζ n) {L M : Type} [Field L] [Field M] (ε : L →+* ℂ)
    (hL : ∀ z : ℂ, z ^ n = 1 → ∃ x, ε x = z) (e : L →+* M) (j : O →+* M) (hj : Function.Injective j) :
    ∃ a : ℕ, a.Coprime n ∧ ∀ (u : rootsOfUnity n O) (x : L), ε x = ((ι u : ℂˣ) : ℂ) → e x = j (((u : Oˣ) ^ a : Oˣ) : O) := by sorry
