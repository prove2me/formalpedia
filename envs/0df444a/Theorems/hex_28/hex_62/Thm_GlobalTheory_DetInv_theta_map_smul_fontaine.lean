-- Prove2me | Theorems.hex_28.hex_62.Thm_GlobalTheory_DetInv_theta_map_smul_fontaine
-- name    : GlobalTheory.DetInv.theta_map_smul_fontaine
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:30:41.022977+00:00
-- url     : https://prove2.me/theorems/2862fa17-9505-44a1-8c79-32c8646a0ad3
-- title:
--   Det Inv: theta map smul fontaine
-- statement:
--   The Det Inv construction uses the theta map smul fontaine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaProjection.lean#L7-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaProjection.lean#L7-L14

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_60.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv

theorem GlobalTheory.DetInv.theta_map_smul_fontaine {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O] {Λ : Type} [CommRing Λ] [Algebra ℤ_[p] Λ]
    (σ : Λ →+* O) (f : RL p O Λ →+* O) (hf : IsTheta σ f) (a : Ainf p O) (r : RL p O Λ) :
    f (a • r) = WittVector.fontaineTheta O p a * f r := by sorry
