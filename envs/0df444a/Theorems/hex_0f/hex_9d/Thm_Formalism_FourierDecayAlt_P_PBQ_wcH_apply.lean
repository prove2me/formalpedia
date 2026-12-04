-- Prove2me | Theorems.hex_0f.hex_9d.Thm_Formalism_FourierDecayAlt_P_PBQ_wcH_apply
-- name    : Formalism.FourierDecayAlt.P.PBQ.wcH_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:40:09.416145+00:00
-- url     : https://prove2.me/theorems/0f9dd872-731c-5341-bd7e-ac711d864072
-- title:
--   PBQ: wc H apply
-- statement:
--   The PBQ construction uses the wc H apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RulesOnPbT.lean#L113-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RulesOnPbT.lean#L113-L126

import Definitions.hex_bf.hex_3d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDomP
import Definitions.hex_c2.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UwClosedSubgroup
import Definitions.hex_8b.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RulesOnPbT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBQ
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k : ℕ}

theorem Formalism.FourierDecayAlt.P.PBQ.wcH_apply {j ρ : ℕ} (hρ : 1 ≤ ρ) (a : Fin j → ℂ) (α : Fin j) (v : Fin (2 * ρ + k + 1)) :
    (G.wMat j * (Matrix.of (cL (k := k) (ρ := ρ) a))ᴴ * Hpk k ρ) α v = if v.val = 0 then conj (a α) else 0 := by sorry
