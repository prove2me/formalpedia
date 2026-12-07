-- Prove2me | Theorems.hex_25.hex_4d.Thm_GlobalTheory_CompanionTheory_GaussLam_modulus_neg_eq
-- name    : GlobalTheory.CompanionTheory.GaussLam.modulus_neg_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:28:56.241858+00:00
-- url     : https://prove2.me/theorems/254d4ce3-8b80-5e73-a29d-da934a6f10dc
-- title:
--   Gauss Lam: modulus neg eq
-- statement:
--   The Gauss Lam construction uses the modulus neg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilConstantQuadraticCharacter.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilConstantQuadraticCharacter.lean#L16-L22

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_ff.hex_c1.Def_GroundTheory_LocalFields_LocalFourierMult
import Definitions.hex_da.hex_a3.Def_GroundTheory_LocalFields_LocalZetaTate
import Definitions.hex_81.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilConstantQuadraticCharacter
import Theorems.hex_28.hex_38.Thm_GroundTheory_LocalField_modulus_neg_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaussLam
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.GaussLam.modulus_neg_eq (x : F) : modulus (-x) = modulus x := by sorry
