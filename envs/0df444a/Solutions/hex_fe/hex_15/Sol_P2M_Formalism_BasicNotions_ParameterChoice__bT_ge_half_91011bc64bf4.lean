-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_ParameterChoice__bT_ge_half_91011bc64bf4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:28:16.307288+00:00
-- url     : https://prove2.me/submissions/d8c01704-63bf-4c0f-9a7d-b92c84816c3e

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField
open LevelStarExponents
open Formalism.BasicNotions.ParameterChoice'
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.BasicNotions.ParameterChoice'
theorem _root_.solution (P : ParameterChoice' D L) (τ : D.what₂.Tau) (t : D.host.TT) (hm : 0 < D.R.m)
    (ht : (D.eTau τ : D.R.GG) = D.R.tau1 t) :
    (((D.hc τ).b ⟨0, hm⟩ : ℚ) : ℝ) / 2 ≤ (L.bT t : ℝ) := by
  rw [P.topPlace_first_bound τ t hm ht]
  have hb := L.bT_ge t
  have hx : 1 < L.sc.x := L.sc.one_lt_alt
  have hbpos : 0 < L.sc.b' := by
    unfold Scale.b' Scale.a Scale.X' Scale.b
    have : 0 < L.sc.x := by linarith
    positivity
  have hfl : ((⌊L.sc.b' / L.sc.x⌋ : ℤ) : ℝ) ≤ L.sc.b' / L.sc.x := Int.floor_le _
  have hdiv : L.sc.b' / L.sc.x ≤ L.sc.b' := div_le_self hbpos.le hx.le
  linarith
end Formalism.BasicNotions.ParameterChoice'
