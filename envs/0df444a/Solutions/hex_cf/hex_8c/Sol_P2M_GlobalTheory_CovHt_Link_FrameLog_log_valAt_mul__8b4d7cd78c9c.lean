-- Prove2me | solution 1 for P2M_GlobalTheory_CovHt_Link_FrameLog_log_valAt_mul__8b4d7cd78c9c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T06:48:36.80607+00:00
-- url     : https://prove2.me/submissions/8ddb8923-bfcc-4e4a-8c8c-088a98bbee94

import Mathlib
import Definitions.hex_37.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSymEqSingle
import Definitions.hex_cf.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormLeExpWeightGap
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_c2.hex_25.Thm_GlobalTheory_ShFam_Pad_HTBound_Rep_map_mul
import Theorems.hex_a3.hex_a8.Thm_GlobalTheory_SmallInduced_valAt_mul
import Theorems.hex_d1.hex_05.Thm_GlobalTheory_SmallInduced_valAt_ne_zero
import Theorems.hex_58.hex_86.Thm_GlobalTheory_TrueGeo_IndScale_valAt_ne_zero
import Theorems.hex_8e.hex_e7.Thm_GlobalTheory_TrueGeo_InducedIsom_valAt_ne_zero
import Theorems.hex_c6.hex_f9.Thm_GlobalTheory_TrueGeo_OfModel_valAt_mul
import Theorems.hex_ff.hex_71.Thm_GlobalTheory_TrueGeo_ResReg_regAt
import Theorems.hex_17.hex_ae.Thm_GlobalTheory_TrueGeo_Res_valAt_mul
import Theorems.hex_bd.hex_13.Thm_GlobalTheory_TrueGeo_Res_valAt_ne_zero
import Theorems.hex_3f.hex_07.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_mul
import Theorems.hex_63.hex_92.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_ne_zero
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.CovHt.Link.FrameLog
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {v : HeightOneSpectrum (𝓞 F)} (ε : Ext v) (y : AlgPt Y)
namespace GlobalTheory.CovHt.Link.FrameLog
theorem _root_.solution {a b : Y.Fn} (ha : UnitAt (below y.1) a) (hb : UnitAt (below y.1) b) :
    Real.log (ε.w (valAt y.1 (a * b))) = Real.log (ε.w (valAt y.1 a)) + Real.log (ε.w (valAt y.1 b)) := by
  rw [SmallSec.valAt_mul ha.regAt hb.regAt, map_mul,
    Real.log_mul (ε.w.pos (SmallSec.valAt_ne_zero ha)).ne' (ε.w.pos (SmallSec.valAt_ne_zero hb)).ne']
end GlobalTheory.CovHt.Link.FrameLog
