-- Prove2me | Theorems.hex_0d.hex_55.Thm_GlobalTheory_NormSum_RepAt_exists_int
-- name    : GlobalTheory.NormSum.RepAt.exists_int
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:44:09.189711+00:00
-- url     : https://prove2.me/theorems/0d55636f-4e73-4d89-861a-8d070021c9ce
-- title:
--   Rep At: exists int
-- statement:
--   The Rep At construction uses the exists int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsUnitaryClassRepTrivialAtCm.lean#L335-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsUnitaryClassRepTrivialAtCm.lean#L335-L364

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembership
import Definitions.hex_ec.hex_30.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryGroupWeakApproximationAtPrimes
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_38.hex_a7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConjugateMinimaInstance
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.RepAt
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)

theorem GlobalTheory.NormSum.RepAt.exists_int (c : E →ₐ[F] E) (v : HeightOneSpectrum (𝓞 F)) {n : ℕ} (h : GL (Fin n) 𝒜)
    (hh : h ∈ UPts c (1 : Matrix (Fin n) (Fin n) E) 𝔸)
    (hinv : ((h⁻¹ : GL (Fin n) 𝒜) : Matrix (Fin n) (Fin n) 𝒜) = ((h : Matrix (Fin n) (Fin n) 𝒜).map (sigR c 𝔸))ᵀ)
    (hi : ∀ i j, afsplitEps E v * (h : Matrix (Fin n) (Fin n) 𝒜) i j ∈ 𝒮) :
    ∃ k ∈ UPts c (1 : Matrix (Fin n) (Fin n) E) 𝔸,
      (∀ i j, (k : Matrix (Fin n) (Fin n) 𝒜) i j ∈ 𝒮 ∧
        ((k⁻¹ : GL (Fin n) 𝒜) : Matrix (Fin n) (Fin n) 𝒜) i j ∈ 𝒮) ∧
      ∀ i j, ((h * k : GL (Fin n) 𝒜) : Matrix (Fin n) (Fin n) 𝒜) i j - (1 : Matrix (Fin n) (Fin n) 𝒜) i j =
        (1 - afsplitEps E v) * ((h : Matrix (Fin n) (Fin n) 𝒜) i j - (1 : Matrix (Fin n) (Fin n) 𝒜) i j) := by sorry
