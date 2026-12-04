-- Prove2me | Theorems.hex_34.hex_89.Thm_Formalism_FourierDecayAlt_P_PBQ_domP_sgs
-- name    : Formalism.FourierDecayAlt.P.PBQ.domP_sgs
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:38:18.222755+00:00
-- url     : https://prove2.me/theorems/34897e84-c162-5c95-8710-d52f92bff5aa
-- title:
--   PBQ: dom P sgs
-- statement:
--   The PBQ construction uses the dom P sgs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RulesOnPbT.lean#L204-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RulesOnPbT.lean#L204-L207

import Definitions.hex_bf.hex_3d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDomP
import Definitions.hex_c2.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UwClosedSubgroup
import Definitions.hex_8b.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RulesOnPbT
import Theorems.hex_6a.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_pp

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
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PBQ.domP_sgs {r : ℕ} (Bs : B.RealPlaceData k r Wp Wq) (j : ℕ) {pp : B.SS k r} (hp : Bs.inSS pp) {g : Q.Mx k r}
    (hg : g ∈ domP k r j Bs.z Bs.z') : B.sgs pp g ∈ domP k r j Bs.z Bs.z' := by sorry
