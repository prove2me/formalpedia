-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JDB.db_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:33:12.483008+00:00
-- url     : https://prove2.me/submissions/ebb0b307-f39b-4ff1-91bb-1d24dc1daa18

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_3d.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_rk
import Theorems.hex_af.hex_0e.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_basic
import Theorems.hex_96.hex_5e.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_uN
import Theorems.hex_cd.hex_f3.Thm_P2M_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_b_le_337cb4b96f9b
import Theorems.hex_70.hex_7d.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_bT
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JDB
open Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.GlobalTheoryTheory.JDB
theorem _root_.solution {D : D7} (L : SizeData₂ D) (S : SizesAt L) (hx : 3 ≤ L.sc.x) :
    ∀ u ρ, StandardLattice.IsTop D ρ → StandardLattice.uN D u ρ 0 ≤ 2 * L.sc.a ∧ -L.sc.a ≤ StandardLattice.uN D u ρ (D.R.k - 1) := by
  intro u ρ htop
  obtain ⟨hk3, hm2, hkt, hkr, hn1, hf, hmk⟩ := db_rk D
  obtain ⟨hL1, hLx, hb2, hkb, hvb, hlx⟩ := db_basic L S hx
  have hkN := D.R.m_add_three_le_k
  have hk0 : 0 < D.R.k := by omega
  have hx1 : 1 ≤ L.sc.x := by linarith
  have htop' : (D.eTau ρ : D.R.GG) ∈ D.host.topPlaces := htop
  unfold Host.topPlaces at htop'
  obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp htop'
  obtain ⟨a1, a2⟩ := L.top_u ρ ⟨t, ht⟩ hk0 heq.symm
  rw [db_uN u ρ 0 hk0, db_uN u ρ (D.R.k - 1) (by omega), D.hcW_first u ρ hk0, D.hcW_last u ρ hk0, a1, a2]
  obtain ⟨w1, w2⟩ := L.aT_win ⟨t, ht⟩
  have ha : L.sc.a = L.sc.x * L.sc.b := rfl
  have ha3 : 3 * L.sc.b ≤ L.sc.a := by rw [ha]; nlinarith
  have ha0 : 0 < L.sc.a := by linarith
  have hxa : 1 ≤ L.sc.x ^ (Scale.A / 2) := Real.one_le_rpow hx1 (by unfold Scale.A; norm_num)
  have hden : 3 ≤ (D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2) := by nlinarith
  have h3 : L.sc.a / ((D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2)) ≤ L.sc.a / 3 :=
    div_le_div_of_nonneg_left ha0.le (by norm_num) hden
  have hbT := db_bT L S hx ⟨t, ht⟩
  have hb'b := db_b'le L S hx
  constructor <;> linarith
end Formalism.MainNotions.GlobalTheoryTheory.JDB
