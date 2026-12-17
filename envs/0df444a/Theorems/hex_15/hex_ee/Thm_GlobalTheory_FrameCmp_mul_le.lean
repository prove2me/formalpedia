-- Prove2me | Theorems.hex_15.hex_ee.Thm_GlobalTheory_FrameCmp_mul_le
-- name    : GlobalTheory.FrameCmp.mul_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:13:57.27343+00:00
-- url     : https://prove2.me/theorems/15eea5b4-fd7f-5cd6-bca8-b790eba00699
-- title:
--   Frame Cmp: mul le
-- statement:
--   The Frame Cmp construction uses the mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameChangeTri.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameChangeTri.lean#L30-L35

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_6f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLeOfNonarch
import Definitions.hex_79.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameChangeTri
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_5e.hex_cf.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FiniteDegreeMorphisms_ScalesDeg_mul_le
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameCmp
variable {K : Type} [Field K] (w : AbsoluteValue K ℝ)

theorem GlobalTheory.FrameCmp.mul_le (hw : IsNonarchimedean w) {m n o : Type} [Fintype n] (A : Matrix m n K) (B : Matrix n o K)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : ∀ i j, w (A i j) ≤ a) (hB : ∀ i j, w (B i j) ≤ b) (i : m) (k : o) :
    w ((A * B) i k) ≤ a * b := by sorry
