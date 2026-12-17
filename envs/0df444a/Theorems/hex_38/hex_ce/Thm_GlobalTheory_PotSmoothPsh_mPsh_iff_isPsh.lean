-- Prove2me | Theorems.hex_38.hex_ce.Thm_GlobalTheory_PotSmoothPsh_mPsh_iff_isPsh
-- name    : GlobalTheory.PotSmoothPsh.mPsh_iff_isPsh
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:09:36.15438+00:00
-- url     : https://prove2.me/theorems/38ce1f30-36bc-5ce6-9614-60d618b13198
-- title:
--   Pot Smooth Psh: m Psh iff is Psh
-- statement:
--   The Pot Smooth Psh construction uses the m Psh iff is Psh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricSmoothPshIffPotentialPsh.lean#L130-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricSmoothPshIffPotentialPsh.lean#L130-L153

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_37.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPotentialPositiveOnComponents
import Definitions.hex_44.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMetricOnLineGram
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_46.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricSmoothPshIffPotentialPsh
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.Mean4O
open Filter Topology GlobalTheory.ChartGlue
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PotSmoothPsh
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
variable {e : ℕ} {M : Man e} (I : ManIs M Y) (a : Fin (M.n + 1)) {Δ : Y.Dv}
variable {M' : Man Y.dim} (I' : ManIs M' Y) (a' : Fin (M'.n + 1))

theorem GlobalTheory.PotSmoothPsh.mPsh_iff_isPsh {m : Var.Met Y (I'.ε a') Δ} (hm : Var.mSmooth Y (I'.ε a') Δ m) {Q : LocPot (M'.X a')}
    (hQ : IsPot (C := cxSt F) (I'.pt a') m Q) (hQ' : IsPotential (M'.A a') Q) :
    Var.mPsh Y (I'.ε a') Δ m 0 ↔ IsPsh (M'.A a') Q := by sorry
