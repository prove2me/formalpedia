-- Prove2me | Theorems.hex_2b.hex_01.Thm_GlobalTheory_EtaleCoker_discr_isUnit
-- name    : GlobalTheory.EtaleCoker.discr_isUnit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:17:49.486105+00:00
-- url     : https://prove2.me/theorems/2b0105b3-543d-4e79-bfdb-a72025d14d3e
-- title:
--   Etale Coker: discr is Unit
-- statement:
--   The Etale Coker construction uses the discr is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiscrIsUnit.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiscrIsUnit.lean#L10-L17

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_fe.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfEtaleAtHeightOnePrimes
import Definitions.hex_db.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscrIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open TensorProduct
open GlobalTheory GlobalTheory.EtaleCoker

theorem GlobalTheory.EtaleCoker.discr_isUnit (S A : Type) [CommRing S] [IsLocalRing S] [CommRing A] [Algebra S A]
    [Algebra.Etale S A] {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι S A) :
    IsUnit (Algebra.discr S b) := by sorry
