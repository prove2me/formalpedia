-- Prove2me | Theorems.hex_23.hex_ff.Thm_GlobalTheory_ChainPts_Forget_isExt_of_isExtA
-- name    : GlobalTheory.ChainPts.Forget.isExt_of_isExtA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T22:36:07.949718+00:00
-- url     : https://prove2.me/theorems/23ff0053-97a2-55e4-ad6a-6afb8912a7fa
-- title:
--   Forget: is Ext of is Ext A
-- statement:
--   The Forget construction uses the is Ext of is Ext A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainPtsWStOfEqChainSt.lean#L83-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainPtsWStOfEqChainSt.lean#L83-L87

import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_af.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainPtsWStOfEqChainSt
import Theorems.hex_82.hex_ed.Thm_P2M_GlobalTheory_ChainPts_Examples__isExt_of_isExtA_8327c56c3ad4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.ChainPts
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.Forget
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ} [Fact p.Prime]
  {B : Vert.Model O} {Λ : Type} [CommRing Λ]

theorem GlobalTheory.ChainPts.Forget.isExt_of_isExtA {F₁ F₂ F₃ : AM B Λ} {G₁ G₂ G₃ : B.X.Modules} (h : IsExtA F₁ F₂ F₃) (e₁ : F₁.V ≅ G₁)
    (e₂ : F₂.V ≅ G₂) (e₃ : F₃.V ≅ G₃) : IsExt G₁ G₂ G₃ := by sorry
