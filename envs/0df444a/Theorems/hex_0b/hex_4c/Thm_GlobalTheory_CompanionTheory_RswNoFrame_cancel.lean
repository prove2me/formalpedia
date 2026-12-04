-- Prove2me | Theorems.hex_0b.hex_4c.Thm_GlobalTheory_CompanionTheory_RswNoFrame_cancel
-- name    : GlobalTheory.CompanionTheory.RswNoFrame.cancel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:32:49.253482+00:00
-- url     : https://prove2.me/theorems/0b4c1e95-d511-5f63-8331-9b2f8a9ed21c
-- title:
--   Rsw No Frame: cancel
-- statement:
--   The Rsw No Frame construction uses the cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongrOverOfFrame.lean#L173-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongrOverOfFrame.lean#L173-L234

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_56.hex_ec.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_HermitianHassePrincipleHolds
import Definitions.hex_6f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsGlIsometryCompEqOfNondegenerate
import Definitions.hex_d4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongrOverOfFrame
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix TensorProduct
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RswNoFrame
variable {E : Type*} [Field E]

theorem GlobalTheory.CompanionTheory.RswNoFrame.cancel {N r t : ℕ} (c : E →+* E) (hc : ∀ x, c (c x) = x) (h2 : (2 : E) ≠ 0)
    (ε : (Fin t ⊕ Fin t) ⊕ Fin r ≃ Fin N) {G : Matrix (Fin N) (Fin N) E}
    {w b : Matrix (Fin r) (Fin r) E} (hw : ∀ i j, c (w i j) = w j i) (hwd : w.det ≠ 0)
    {S : Matrix (Fin N) ((Fin t ⊕ Fin t) ⊕ Fin r) E} (hS : st c S * G * S = hsum t w)
    {P : Matrix (Fin N) (Fin N) E} (hP : P.det ≠ 0) (h : hhat ε b = Pᵀ * G * P.map c) :
    ∃ Q : Matrix (Fin r) (Fin r) E, Q.det ≠ 0 ∧ b = Qᵀ * w * Q.map c := by sorry
