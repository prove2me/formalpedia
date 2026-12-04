-- Prove2me | solution 1 for Formalism.L2.SG.TermTieOf.toRec_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:18:10.99943+00:00
-- url     : https://prove2.me/submissions/4b7f6161-d96c-4a9a-b8f1-717592872ff5

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_59.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_CntLocal
import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
import Theorems.hex_5a.hex_d2.Thm_Formalism_L2_SG_TermTieOf_toRec_mk
import Theorems.hex_cd.hex_47.Thm_Formalism_L2_SG_TermTieOf_rowLat_rec
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_02.hex_33.Thm_Formalism_L2_SG_Pf_generic_isomorphism_holds
import Theorems.hex_eb.hex_d7.Thm_Formalism_L2_SG_TermDef_isGen_mk
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_0c.hex_4f.Thm_term_function_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.Saturated
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} (W : WittDat X) (Y : Formalism.L2.SG.Full.Full X)
variable {W Y}
variable (W Y)
variable {W Y}
namespace Formalism.L2.SG.TermTieOf
theorem _root_.solution (hL : LatIso D) {u u' : D.what₂.Word} (t : RT Y u u') :
    (toRec W Y t).generic ↔ t.generic := by
  show TermDef.IsGen (Formalism.HermitianLatticesTheory.gmap (W.δ u) t.lam) (lf D (FlagOfWord W u))
      (TermDef.PD D (Formalism.HermitianLatticesTheory.gmap (W.δ u) t.lam) (lf D (FlagOfWord W u)) u') (gS D) (toRec W Y t).cls ↔
    TermDef.IsGen t.lam (lf D (X.Fu u)) (TermDef.PD D t.lam (lf D (X.Fu u)) u') (gS D) t.cls
  have hx : t.cls = TermDef.mk _ _ _ (Quot.out t.cls) := (Quot.out_eq t.cls).symm
  rw [← toRec_mk W Y t]
  conv_rhs => rw [hx]
  refine (TermDef.isGen_mk (gS D)
      ((term_function_const D u u' (FlagOfWord W u) _ (rowLat_rec hL t.lam t.mem)).2.2.2.1) _).trans
    (Iff.trans ?_ (TermDef.isGen_mk (gS D)
      ((term_function_const D u u' (X.Fu u) t.lam ((Y.rowsOK u).1 t.lam t.mem)).2.2.2.1) _).symm)
  show IsGeneric (Formalism.HermitianLatticesTheory.gmap (W.δ u) t.lam) (gS D) (mapL (W.δ u) (W.isom u) (lf D (X.Fu u)))
      (mapL (W.δ u) (W.isom u) (Quot.out t.cls).1) ↔ IsGeneric t.lam (gS D) (lf D (X.Fu u)) (Quot.out t.cls).1
  exact Formalism.L2.SG.Pf.generic_isomorphism_holds (gS D) _ _ (W.δ u) (W.isom u) t.lam (lf D (X.Fu u)) (Quot.out t.cls).1
end Formalism.L2.SG.TermTieOf
