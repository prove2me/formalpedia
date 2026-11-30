-- Prove2me | Theorems.hex_0f.hex_b3.Thm_P2M_GlobalTheory_EtC_PrimLoc_isUnit_prod__701c874877c2
-- name    : P2M_GlobalTheory_EtC_PrimLoc_isUnit_prod__701c874877c2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:31:17.085558+00:00
-- url     : https://prove2.me/theorems/0fb3113a-cd83-5ed4-9fa8-49c88b4fefe3
-- title:
--   P2 M Global Theory Et C Prim Loc is Unit prod  701c874877c2: P2 M Global Theory Et C Prim Loc is Unit prod  701c874877c2
-- statement:
--   The P2 M Global Theory Et C Prim Loc is Unit prod  701c874877c2 construction uses the P2 M Global Theory Et C Prim Loc is Unit prod  701c874877c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleLocalPrimitiveRootAndRootsOfUnity.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleLocalPrimitiveRootAndRootsOfUnity.lean#L22-L24

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_34.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocallyIffAffineEtalePointCover
import Definitions.hex_bf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootPowUnitSubProdProperties
import Definitions.hex_60.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAdjoinRootXPowSubC
import Definitions.hex_f9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PrimLoc
open Polynomial

theorem P2M_GlobalTheory_EtC_PrimLoc_isUnit_prod__701c874877c2 {R : Type*} [CommRing R] (S : Finset ℕ) (f : ℕ → R) (h : ∀ a ∈ S, IsUnit (f a)) :
    IsUnit (∏ a ∈ S, f a) := by sorry

alias «GlobalTheory».«EtC».«PrimLoc».«isUnit_prod'» := P2M_GlobalTheory_EtC_PrimLoc_isUnit_prod__701c874877c2
