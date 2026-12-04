-- Prove2me | Theorems.hex_1f.hex_70.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_inner_vecT
-- name    : Formalism.FourierDecayAlt.P.CutBP.GT.inner_vecT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:39:29.647186+00:00
-- url     : https://prove2.me/theorems/1f708285-18fe-5c71-bb1c-23591420741e
-- title:
--   GT: inner vec T
-- statement:
--   The GT construction uses the inner vec T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermTopVec.lean#L33-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermTopVec.lean#L33-L44

import Definitions.hex_74.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTop
import Definitions.hex_b0.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.GT
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {I : Type} [Fintype I]

theorem Formalism.FourierDecayAlt.P.CutBP.GT.inner_vecT (p : KB.Pl P Wp Wq) (N : ℕ) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (Fi : I → B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (L : I → (Wq →L[ℂ] Wp) →L[ℂ] HS Wp Wq) (Q Q' : C.LPt) :
    ⟪vecT p N c Fi L Q, vecT p N c Fi L Q'⟫_ℂ =
      ∑ i, (c i : ℂ) * ⟪(omT p N Q : ℂ) • L i (p.V (Fi i) Q), (omT p N Q' : ℂ) • L i (p.V (Fi i) Q')⟫_ℂ := by sorry
