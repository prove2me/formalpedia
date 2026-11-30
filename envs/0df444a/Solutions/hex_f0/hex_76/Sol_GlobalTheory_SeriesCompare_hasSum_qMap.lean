-- Prove2me | solution 1 for GlobalTheory.SeriesCompare.hasSum_qMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:31:39.197358+00:00
-- url     : https://prove2.me/submissions/a0cf7317-0d73-488a-b5de-2ae4e0f5e34a

import Mathlib
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
import Definitions.hex_06.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CubNSucc
import Definitions.hex_b0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationWeilPairingProperties
import Definitions.hex_96.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormRepGeneratorsAndThetaSeriesTerm
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_e3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SummableVtQT
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SummableEvTOfQMap
import Theorems.hex_8b.hex_af.Thm_GlobalTheory_Ex_NumD_Hom_rel_iff
import Theorems.hex_83.hex_99.Thm_GlobalTheory_Ex_NumD_hom_transport
import Theorems.hex_8a.hex_47.Thm_ReciprocityTheory_ChartRestriction_G_Chart_rel_iff
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Ex GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.SeriesCompare
variable {C : Type} [NormedField C] {N N' M M' : NumD C} {n : ℕ} (I : NumD.Hom (RingHom.id C) N M)
  (I' : NumD.Hom (RingHom.id C) N' M')
namespace GlobalTheory.SeriesCompare
theorem _root_.solution (hl : I.lam = 1) {m : ℕ} (hm : Odd m) (p : N.QT (m ^ 2)) (v : C) :
    HasSum (M.txT m (qMap I _ p)) v ↔ HasSum (N.txT m p) v := by
  rw [← I.e.toEquiv.hasSum_iff]
  refine iff_of_eq (congrArg (HasSum · v) (funext fun χ => ?_))
  have := ((NumD.hom_transport C C _ N M I).2.2.2.2 m hm p (qMap I _ p) rfl ((rel_iff I).2 rfl) χ).1
  rw [hl, Units.val_one, one_mul] at this
  exact this
end GlobalTheory.SeriesCompare
