-- Prove2me | solution 1 for P2M_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_b_le_337cb4b96f9b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:12:41.661475+00:00
-- url     : https://prove2.me/submissions/7c6ceccf-d49e-4063-ac84-61f69af487cd

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_3d.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_rk
import Theorems.hex_af.hex_0e.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_basic
import Theorems.hex_44.hex_ff.Thm_P2M_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_b_pos_d8c9f7f17efc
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
theorem _root_.solution {D : D7} (L : SizeData₂ D) (S : SizesAt L) (hx : 3 ≤ L.sc.x) : L.sc.b' ≤ L.sc.b := by
  obtain ⟨hk3, hm2, hkt, hkr, hn1, hf, hmk⟩ := db_rk D
  obtain ⟨hL1, hLx, hb2, hkb, hvb, hlx⟩ := db_basic L S hx
  have hx0 : 0 < L.sc.x := by linarith
  have hx1 : 1 ≤ L.sc.x := by linarith
  have hE1 : 1 ≤ L.sc.x ^ L.sc.eps := hL1
  have hb0 : 0 < L.sc.b := by linarith
  have hη := L.etaSz_pos
  have hSc := L.Sc_pos
  have hb'0 := db_b'pos L
  obtain ⟨-, -, -, hKR, -, -, -, -, -, -, -, -, -, hEta, -⟩ := S
  have h9 : (D.R.r : ℝ) * (L.sc.b' + L.Sc) * Real.log L.sc.x * szlA L ≤ L.de2 * D.R.m * L.sc.b :=
    hEta.2.2.2.2.2.2.2.2
  have hd0 := L.thickDensity_pos
  have hd1 := L.thickDensity_le_one
  have hmd : 0 < (D.R.m : ℝ) * L.de2 := mul_pos (by linarith) hd0
  have e1 : (D.R.r : ℝ) * (L.sc.b' + L.Sc) * Real.log L.sc.x * szlA L =
      (D.R.r : ℝ) * (L.sc.b' + L.Sc) * Real.log L.sc.x * ((D.R.k : ℝ) * L.sc.x ^ L.sc.eps) /
        ((D.R.m : ℝ) * L.de2) := by
    unfold szlA; ring
  rw [e1, div_le_iff₀ hmd] at h9
  have s1 : L.sc.b' * D.R.k ≤ (L.sc.b' + L.Sc) * D.R.k :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have p1 : 0 ≤ (L.sc.b' + L.Sc) * D.R.k := by positivity
  have s2 : (L.sc.b' + L.Sc) * D.R.k ≤ (D.R.r : ℝ) * ((L.sc.b' + L.Sc) * D.R.k) :=
    le_mul_of_one_le_left p1 (by linarith)
  have p2 : 0 ≤ (D.R.r : ℝ) * ((L.sc.b' + L.Sc) * D.R.k) := mul_nonneg (by linarith) p1
  have s3 : (D.R.r : ℝ) * ((L.sc.b' + L.Sc) * D.R.k) ≤
      (D.R.r : ℝ) * ((L.sc.b' + L.Sc) * D.R.k) * Real.log L.sc.x := le_mul_of_one_le_right p2 hlx
  have p3 : 0 ≤ (D.R.r : ℝ) * ((L.sc.b' + L.Sc) * D.R.k) * Real.log L.sc.x :=
    mul_nonneg p2 (by linarith)
  have s4 : (D.R.r : ℝ) * ((L.sc.b' + L.Sc) * D.R.k) * Real.log L.sc.x ≤
      (D.R.r : ℝ) * ((L.sc.b' + L.Sc) * D.R.k) * Real.log L.sc.x * L.sc.x ^ L.sc.eps :=
    le_mul_of_one_le_right p3 hE1
  have e2 : (D.R.r : ℝ) * ((L.sc.b' + L.Sc) * D.R.k) * Real.log L.sc.x * L.sc.x ^ L.sc.eps =
      (D.R.r : ℝ) * (L.sc.b' + L.Sc) * Real.log L.sc.x * ((D.R.k : ℝ) * L.sc.x ^ L.sc.eps) := by ring
  have hm2L : (D.R.m : ℝ) ^ 2 * L.sc.L ≤ D.R.k := hKR.2.2.2.2.1
  have hm2k : (D.R.m : ℝ) ^ 2 ≤ D.R.k := by nlinarith [sq_nonneg (D.R.m : ℝ)]
  have hd2 : L.de2 ^ 2 ≤ 1 := by nlinarith
  have u1 : L.de2 * D.R.m * L.sc.b * ((D.R.m : ℝ) * L.de2) = L.de2 ^ 2 * ((D.R.m : ℝ) ^ 2 * L.sc.b) := by
    ring
  have u2 : L.de2 ^ 2 * ((D.R.m : ℝ) ^ 2 * L.sc.b) ≤ 1 * ((D.R.m : ℝ) ^ 2 * L.sc.b) :=
    mul_le_mul_of_nonneg_right hd2 (by positivity)
  have u3 : (D.R.m : ℝ) ^ 2 * L.sc.b ≤ D.R.k * L.sc.b := mul_le_mul_of_nonneg_right hm2k hb0.le
  have fin : L.sc.b' * D.R.k ≤ L.sc.b * D.R.k := by linarith
  exact le_of_mul_le_mul_right fin (by linarith)
end Formalism.MainNotions.GlobalTheoryTheory.JDB
