-- Prove2me | solution 1 for GlobalTheory.Mean4O.CoverInt.transDet_tChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:42:09.787612+00:00
-- url     : https://prove2.me/submissions/6a065ed6-1471-4bbb-abb1-057afdcfbad8

import Mathlib
import Definitions.hex_bd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTChartSource
import Definitions.hex_fc.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedChartHolomorphicCompat
import Theorems.hex_b8.hex_5f.Thm_GlobalTheory_Mean4O_CoverInt_tChart_trans_eq
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_4f.hex_c2.Thm_GlobalTheory_Mean4O_CoverInt_tChart_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4 GlobalTheory.Mean4O
open MeasureTheory GlobalTheory.ChartGlue GlobalTheory.Mean4O.CoverInt
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CoverInt
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {e : ℕ} {M : Man e}
namespace GlobalTheory.Mean4O.CoverInt
theorem _root_.solution (I : ManIs M Y) {a : Fin (M.n + 1)} (c c' : AlgChart Y.str (I.ε a) e)
    (x : M.X a) : transDet (tChart I c) (tChart I c') x = transDet c.e c'.e (I.pt a x) := by
  rw [transDet, transDet, tChart_trans_eq, tChart_apply]
end GlobalTheory.Mean4O.CoverInt
