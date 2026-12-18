-- Prove2me | Theorems.hex_17.hex_f7.Thm_GlobalTheory_ThK_exists_so_integral_ne_zero
-- name    : GlobalTheory.ThK.exists_so_integral_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:00:48.97249+00:00
-- url     : https://prove2.me/theorems/17f70e8e-6985-58f0-b58c-60058531a9be
-- title:
--   Th K: exists so integral ne zero
-- statement:
--   The Th K construction uses the exists so integral ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroThetaLiftSoType.lean#L22-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroThetaLiftSoType.lean#L22-L59

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtUniformizerNotRootOfUnityStatement
import Definitions.hex_cf.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatLocalApproximationStatement
import Definitions.hex_7b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicThetaAdditiveStatement
import Definitions.hex_df.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicRestrictedTensorStatement
import Definitions.hex_a6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroThetaLiftSoType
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.ThK

theorem GlobalTheory.ThK.exists_so_integral_ne_zero : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' → G.q = 0 → ∀ Φ' ∈ PolData B G.M', G.M'.I om' Φ' ≠ 0 →
    ∃ Φ'' ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁, G.M'.I om' Φ'' ≠ 0 := by sorry
