-- Prove2me | solution 1 for GlobalTheory.DetHT.testPtSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:14:04.521487+00:00
-- url     : https://prove2.me/submissions/5fb744aa-420a-4f69-bc84-d042307bb4c3

import Mathlib
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_aa.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDvrExtension
import Definitions.hex_7a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestPointStatement
import Theorems.hex_da.hex_0a.Thm_GlobalTheory_DetHT_TestPt_exists_integral_point
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d9.hex_6b.Thm_GlobalTheory_GtDescent_exists_integral_point
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_28.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_projProper


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj
open GlobalTheory GlobalTheory.DetHT
namespace GlobalTheory.DetHT
theorem _root_.solution : TestPtSt := by
  intro E _ _ _ H Dw l Xo c Z p _ _ P hP
  obtain ⟨K, _, k, z, hK, hz⟩ := hP
  obtain ⟨T, kO, yT, hT, hkO, h⟩ :=
    TestPt.exists_integral_point Z.s (projProper _ _ _ Z.proj) p k hK (z ≫ Z.j)
  refine ⟨spMap kO ≫ yT, ?_, T, kO, yT, hT, hkO, rfl⟩
  rw [h, hz, Category.assoc]
end GlobalTheory.DetHT
