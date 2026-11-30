-- Prove2me | Theorems.hex_0b.hex_8a.Thm_GlobalTheory_AbhyankarBC_exists_smul_mem_integralClosure_tensor
-- name    : GlobalTheory.AbhyankarBC.exists_smul_mem_integralClosure_tensor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:06:37.175566+00:00
-- url     : https://prove2.me/theorems/0b8a97c4-1896-56f7-be55-3de970169e8b
-- title:
--   Abhyankar BC: exists smul mem integral Closure tensor
-- statement:
--   The Abhyankar BC construction uses the exists smul mem integral Closure tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbhyankarEtaleIntegralClosureRootUniformizer.lean#L74-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbhyankarEtaleIntegralClosureRootUniformizer.lean#L74-L98

import Mathlib
import Definitions.hex_d2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbhyankarDvrOfIsSeparableStatement
import Definitions.hex_47.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleIntegralClosureTensorOfEtaleOfIsIntegralStatement
import Definitions.hex_de.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbhyankarEtaleIntegralClosureRootUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct

theorem GlobalTheory.AbhyankarBC.exists_smul_mem_integralClosure_tensor : ∀ (S K L D : Type) [CommRing S] [IsDomain S] [Field K] [Algebra S K] [IsFractionRing S K]
    [Field L] [Algebra K L] [Algebra S L] [IsScalarTower S K L] [Algebra.IsAlgebraic K L]
    [CommRing D] [Algebra S D], ∀ b : D ⊗[S] L,
    ∃ m ∈ Algebra.algebraMapSubmonoid D (nonZeroDivisors S), m • b ∈ integralClosure D (D ⊗[S] L) := by sorry
