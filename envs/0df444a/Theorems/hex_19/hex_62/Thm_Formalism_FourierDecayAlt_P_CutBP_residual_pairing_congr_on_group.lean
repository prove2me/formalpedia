-- Prove2me | Theorems.hex_19.hex_62.Thm_Formalism_FourierDecayAlt_P_CutBP_residual_pairing_congr_on_group
-- name    : Formalism.FourierDecayAlt.P.CutBP.residual_pairing_congr_on_group
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:01:16.799865+00:00
-- url     : https://prove2.me/theorems/1962d0a8-b712-5563-8284-f145fdf68319
-- title:
--   Cut BP: residual pairing congr on group
-- statement:
--   The Cut BP construction uses the residual pairing congr on group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutLimE.lean#L79-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutLimE.lean#L79-L88

import Definitions.hex_eb.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBP
import Definitions.hex_3e.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGerm
import Definitions.hex_61.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.residual_pairing_congr_on_group {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (p : KB.Pl P Wp Wq)
    {F F₂ : B.Mat P.k P.r → (Wq →L[ℂ] Wp)} (hF : B.CkOn ⊤ (B.GV P.k P.r) F) (hF₂ : B.CkOn ⊤ (B.GV P.k P.r) F₂)
    (h : ∀ g ∈ B.GV P.k P.r, F g = F₂ g) {w : List C.Letter} (hw : KB.CutWord P p.l0 w) :
    p.RR F 0 w [] [] = p.RR F₂ 0 w [] [] := by sorry
