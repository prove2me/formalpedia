-- Prove2me | Theorems.hex_3d.hex_89.Thm_GlobalTheory_LieRead_CovolBasis_sum_lnGrP_eq_neg_log_norm_det
-- name    : GlobalTheory.LieRead.CovolBasis.sum_lnGrP_eq_neg_log_norm_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:25:22.274975+00:00
-- url     : https://prove2.me/theorems/3d89ac7a-0a5a-514f-886f-0fe94bc7cb3b
-- title:
--   Covol Basis: sum ln Gr P eq neg log norm det
-- statement:
--   The Covol Basis construction uses the sum ln Gr P eq neg log norm det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticePadicGradingDet.lean#L41-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticePadicGradingDet.lean#L41-L131

import Mathlib
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
import Definitions.hex_df.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SuccessiveMinimaPositiveNorms
import Definitions.hex_5b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePadicGradingDet
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt GlobalTheory.LieRead Matrix
open GlobalTheory GlobalTheory.LieRead GlobalTheory.LieRead.CovolBasis

theorem GlobalTheory.LieRead.CovolBasis.sum_lnGrP_eq_neg_log_norm_det (K : Type) [Field K] [NumberField K] (g p : ℕ) [Fact p.Prime]
    (j : K →+* ℂ_[p]) (L : Submodule (𝓞 K) (Fin g → K)) (x : Fin g → Fin g → K) (s : ℕ)
    (hxL : ∀ i, x i ∈ L) (hx : LinearIndependent K x) (hs : ¬ p ∣ s)
    (hspan : ∀ v ∈ L, (s : K) • v ∈ Submodule.span (𝓞 K) (Set.range x)) :
    ∑ k : Fin g, lnGrP p j L k = - Real.log ‖j (Matrix.of fun i k => x k i).det‖ := by sorry
