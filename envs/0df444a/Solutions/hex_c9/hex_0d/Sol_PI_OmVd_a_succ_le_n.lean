-- Prove2me | solution 1 for PI.OmVd.a_succ_le_n
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:16:52.474183+00:00
-- url     : https://prove2.me/submissions/72351f64-c4bb-49e4-ab39-27ed9fb4d5e9

import Mathlib
import Definitions.hex_5c.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_AugTCastSucc
import Definitions.hex_96.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVBadTOfIsoX
import Theorems.hex_50.hex_ac.Thm_Formalism_BasicNotions_Ranks_rS_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmVd
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory PI.OmLocU
open Formalism.L2.SG.Pf.NcVal.OmVSt Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.TypedSets
variable {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ)
namespace PI.OmVd
theorem _root_.solution : D.R.rS + 1 + D.R.rS + 1 ≤ X.B.I.n := by
  have h1 := X.n_eq
  have h2 := D.R.rS_two
  have h3 := D.R.m_add_three_le_k
  unfold Ranks.r at h1
  omega
end PI.OmVd
