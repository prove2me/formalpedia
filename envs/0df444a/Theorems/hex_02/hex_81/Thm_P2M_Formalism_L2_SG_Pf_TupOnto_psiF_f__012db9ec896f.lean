-- Prove2me | Theorems.hex_02.hex_81.Thm_P2M_Formalism_L2_SG_Pf_TupOnto_psiF_f__012db9ec896f
-- name    : P2M_Formalism_L2_SG_Pf_TupOnto_psiF_f__012db9ec896f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:53:48.617679+00:00
-- url     : https://prove2.me/theorems/02813a43-4f37-54e4-8618-82631e597b5d
-- title:
--   P2 M Formalism L2 SG Pf Tup Onto psi F f  012db9ec896f: P2 M Formalism L2 SG Pf Tup Onto psi F f  012db9ec896f
-- statement:
--   The P2 M Formalism L2 SG Pf Tup Onto psi F f  012db9ec896f construction uses the P2 M Formalism L2 SG Pf Tup Onto psi F f  012db9ec896f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupOnto.lean#L121-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupOnto.lean#L121-L122

import Mathlib
import Definitions.hex_57.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupLift
import Definitions.hex_c9.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_LatSpanLeSpan
import Definitions.hex_de.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TraceOneHolds
import Definitions.hex_32.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupOnto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupOnto
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
  PI.TermsAtPtFiniteW.HeisW PI.TermsAtPtFiniteW.LeviW
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
  (e f : Fin r → S.V) (hee : ∀ a b, S.hT (e a) (e b) = 0) (hff : ∀ a b, S.hT (f a) (f b) = 0)
  (hef : ∀ a b, S.hT (e a) (f b) = if a = b then 1 else 0)
include hff hef

theorem P2M_Formalism_L2_SG_Pf_TupOnto_psiF_f__012db9ec896f (U U' : Matrix (Fin r) (Fin r) E) (j : Fin r) : psiF e f U U' (f j) = ∑ c, U' c j • f c := by sorry

alias «Formalism».«L2».«SG».«Pf».«TupOnto».«psiF_f'» := P2M_Formalism_L2_SG_Pf_TupOnto_psiF_f__012db9ec896f
