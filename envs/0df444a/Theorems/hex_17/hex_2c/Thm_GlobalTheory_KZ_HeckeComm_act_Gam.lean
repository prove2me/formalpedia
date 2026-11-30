-- Prove2me | Theorems.hex_17.hex_2c.Thm_GlobalTheory_KZ_HeckeComm_act_Gam
-- name    : GlobalTheory.KZ.HeckeComm.act_Gam
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T17:35:51.705508+00:00
-- url     : https://prove2.me/theorems/172c9de9-480a-5f7f-b804-aa3cbe89127a
-- title:
--   Hecke Comm: act Gam
-- statement:
--   The Hecke Comm construction uses the act Gam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModularTowerBAdmissibleHeckeCommute.lean#L122-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModularTowerBAdmissibleHeckeCommute.lean#L122-L125

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Definitions.hex_bb.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HermiteRightFactorOfPrimeDvdDetStatement
import Definitions.hex_d4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sl2CoprimeFactorizationUniqueStatement
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeStableCongruenceConjDiamondMatrixStatement
import Definitions.hex_43.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondMatrixMulCommModGamma1CapGamma0Statement
import Definitions.hex_bd.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerBAdmissibleHeckeCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.HeckeComm
open StabHecke
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℤ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.KZ.HeckeComm.act_Gam (X : Tower Ω ε) (N l : ℕ) [Fact l.Prime] (b : X.Fn l)
    (hb : ∀ g ∈ Gam N l, X.act l (g : M₂) b = b) (g : SL(2, ℤ)) (hg : g ∈ Gam N l)
    (r : M₂) (hr : 0 < r.det) : X.act l ((g : M₂) * r) b = X.act l r b := by sorry
