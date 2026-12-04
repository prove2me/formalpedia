-- Prove2me | solution 1 for GlobalTheory.GoodLat.Road.cuspL2_congr_core_of_lawsM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:49:20.775526+00:00
-- url     : https://prove2.me/submissions/7c7248e2-9c09-468e-99f3-9a2b6dbc79b6

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_8e.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SupremumLattice
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LMLatOfLIntegral
import Definitions.hex_dd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MLatAnyLevelOfFullLattice
import Theorems.hex_3d.hex_58.Thm_GlobalTheory_GoodLat_Road_jMemL2_congr_datum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLat GlobalTheory.GoodLat.Road
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents GlobalTheory.IndefiniteRowSideFullHecke.SupremumLattice
namespace GlobalTheory.GoodLat.Road
theorem _root_.solution {D : D7} {T : Core D} (h : LawsM T) (j : ℕ) (hj : InR D j) (σ : T.Q.c.F →+* ℂ)
    (hσ : GoodEmb T.Q.c σ) (h' : CuspL2 (D := kapRec D) (T.U j) σ (T.V j σ) (T.dict j σ) (T.mu j σ)) :
    L2DefiniteCuspForms (D := kapRec D) (T.U j) σ (T.V j σ) (T.dict j σ) (T.mu j σ) h' := fun a n hd =>
  jMemL2_congr_datum (D := D) (T.V j σ) σ (rdC (T.U j) σ a n) (T.dict j σ) (T.mu j σ) _ (h' a n hd)
    (h.l2Def j hj σ hσ a n hd)
end GlobalTheory.GoodLat.Road
