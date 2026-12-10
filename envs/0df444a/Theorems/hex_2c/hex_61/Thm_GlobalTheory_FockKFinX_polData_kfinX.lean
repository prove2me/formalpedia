-- Prove2me | Theorems.hex_2c.hex_61.Thm_GlobalTheory_FockKFinX_polData_kfinX
-- name    : GlobalTheory.FockKFinX.polData_kfinX
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T10:06:01.155804+00:00
-- url     : https://prove2.me/theorems/2c614cd5-9aa4-5673-bc39-d34da717b47e
-- title:
--   Fock KFin X: pol Data kfin X
-- statement:
--   The Fock KFin X construction uses the pol Data kfin X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolDataKfinX.lean#L21-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolDataKfinX.lean#L21-L45

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_7b.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DblOpOfConst
import Definitions.hex_0d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnlyTrivialPartner
import Definitions.hex_52.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeFixedAtOfSummands
import Definitions.hex_91.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsComplAtBot
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOpMemDStep
import Definitions.hex_e5.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryW
import Definitions.hex_67.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepIntertwinesActionStatement
import Definitions.hex_f6.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaPairPolynomialCompactStatement
import Definitions.hex_42.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataKfinX
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LiftInv GlobalTheory.ThK.LiftSemis
noncomputable section
open GlobalTheory GlobalTheory.FockKFinX

theorem GlobalTheory.FockKFinX.polData_kfinX : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W)
    (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' → ∀ Φ ∈ PolData B M,
    ∃ S : Submodule ℂ (Fn F n d), FiniteDimensional ℂ S ∧ ∀ k ∈ KInf σ X B.emb, om (k, 1) Φ ∈ S := by sorry
