-- Prove2me | Theorems.hex_33.hex_52.Thm_P2M_GlobalTheory_KeyOriginTransport_equiv__tmul_one_822383969feb
-- name    : P2M_GlobalTheory_KeyOriginTransport_equiv__tmul_one_822383969feb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:12:59.354924+00:00
-- url     : https://prove2.me/theorems/3352d9fe-25ec-5d36-b956-74239758e2d2
-- title:
--   P2 M Global Theory Key Origin Transport equiv  tmul one 822383969feb: P2 M Global Theory Key Origin Transport equiv  tmul one 822383969feb
-- statement:
--   The P2 M Global Theory Key Origin Transport equiv  tmul one 822383969feb construction uses the P2 M Global Theory Key Origin Transport equiv  tmul one 822383969feb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapTmulOne.lean#L225-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapTmulOne.lean#L225-L228

import Mathlib
import Definitions.hex_34.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMaximalIdealEqOrigin
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIffEtaleAt
import Definitions.hex_a6.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomExtTensor
import Definitions.hex_57.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapTmulOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KeyOriginTransport
open GlobalTheory.KeyOriginBC
variable {R₁ B₁ S₁ K₁ B DA : Type} [CommRing R₁] [CommRing B₁] [CommRing S₁] [CommRing K₁]
  [CommRing B] [CommRing DA] [Algebra R₁ B₁] [Algebra R₁ S₁] [Algebra S₁ K₁] [Algebra B DA]
  [Algebra B K₁] (β : B →+* B₁) [Algebra R₁ (BC β DA)] [IsFractionRing S₁ K₁]
  (ι : B₁ →+* K₁) (hBK : algebraMap B K₁ = ι.comp β)
  (hD : algebraMap R₁ (BC β DA) = (algebraMap B₁ (BC β DA)).comp (algebraMap R₁ B₁))
  (hι : ι.comp (algebraMap R₁ B₁) = (algebraMap S₁ K₁).comp (algebraMap R₁ S₁))
  (hunit : ∀ s ∈ nonZeroDivisors S₁, IsUnit (s ⊗ₜ[R₁] (1 : BC β DA)))
  (N : Submonoid R₁) [IsLocalization N B₁]

theorem P2M_GlobalTheory_KeyOriginTransport_equiv__tmul_one_822383969feb (s : S₁) :
    equiv₁ β ι hBK hD hι hunit N (s ⊗ₜ[R₁] (1 : BC β DA)) = algebraMap S₁ K₁ s ⊗ₜ[B] (1 : DA) := by sorry

alias «GlobalTheory».«KeyOriginTransport».«equiv₁_tmul_one» := P2M_GlobalTheory_KeyOriginTransport_equiv__tmul_one_822383969feb
