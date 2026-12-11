-- Prove2me | solution 1 for Formalism.L2.Col.stabMapTied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:55:59.78314+00:00
-- url     : https://prove2.me/submissions/d738b170-191a-4ae7-a6c1-3b70bc5088e0

import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_CoordLatticeSelfDualAuxiliary
import Definitions.hex_fa.hex_4a.Def_Formalism_LocalToGlobal_Columns_HsExtUHLast
import Theorems.hex_57.hex_e3.Thm_Formalism_L2_Col_hs_core
import Theorems.hex_12.hex_51.Thm_Formalism_L2_Col_hs_stab_crd
import Theorems.hex_86.hex_75.Thm_Formalism_L2_Col_levPack_stabI
import Theorems.hex_06.hex_3f.Thm_Formalism_L2_Col_hs_iX
import Theorems.hex_ae.hex_09.Thm_Formalism_L2_Col_hs_tilG
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_b9.hex_21.Thm_Formalism_L2_Col_joint_lastVector
import Theorems.hex_c6.hex_56.Thm_Formalism_L2_Col_levelPacking_stabilizer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d) (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurjP d) (hQ : PtSurj d) (hK : LocalLevelIsKOneEverywhere d)
  (S : GSplit (Pr := d.Pr) d.sp.cm) (hI : IwAll d S)
set_option maxHeartbeats 4000000
namespace Formalism.L2.Col
theorem _root_.solution (disc : ∀ u, AtTDisc (d.colRec a) u)
    (moves : ∀ u, AtTMoves (atTTied a hH u) (fun i hi => levelAgreement a hS hH u i hi)) :
    CH.StabMapTied (d.colRec a) (hermCols a hS hQ hK S hI) (hermAtT a hS hH ⟨disc, moves, levelExponentAtT a hS hH hP⟩) := by
  intro u h1 c s
  exact hs_core (E := d.X.E) (N_m_succ d.R) (CF.crdN (d.colRec a) d.R.m le_rfl) (CF.crdP (d.colRec a)) d.sp.iX' (hs_iX a hS)
    ((levelExponentAtT a hS hH hP u).tilG c).1 _ _ (d.tilMv u c).1 s.1.1 (hs_tilG a hS hH hP u c)
    (fun x => hs_stab_crd d.sp.cm (d.sp.X d.R.m).frame (CF.rankN (d.colRec a) d.R.m le_rfl) _ _
      (levPack_stabI d.sp.cm d.hX d.hPr d.σ₀ u (d.lev d.R.m) _ _ _ _ (hK u d.R.m) (hCrd hS u d.R.m le_rfl) _
        (stabMapR (Pr := d.Pr) (W := d.W) (Λ := d.lev) (Finset.Subset.refl _) (ΛM := d.levP) d.hPr u (a.piT_off u) a.levExt c s)) x)
    (fun x => hs_stab_crd d.sp.cm d.sp.X'.frame (CF.rankP (d.colRec a)) _ _
      (levelPacking_stabilizer d.sp.cm d.hPr d.σ₀ d.levP.inv d.reprP hP _ (hCrdP a hS hH hP u) c s) x)
    (levelExponentAtT a hS hH hP u).z0 (d.piT u : d.host.E) (joint_lastVector a hS hH hP u).symm
end Formalism.L2.Col
