-- Prove2me | solution 1 for GlobalTheory.HalfUnit.isUnit_res_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:46:30.404203+00:00
-- url     : https://prove2.me/submissions/aaacbefe-f45f-48fa-8e54-3ac536661249

import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_46.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntegralInverseAtSplitPlacesOfUnitsStatement
import Definitions.hex_6e.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralIdempotentMulOfUnitTopBlockReductions
import Theorems.hex_f6.hex_59.Thm_GlobalTheory_HalfUnit_redM_map
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HalfUnit
namespace GlobalTheory.HalfUnit
theorem _root_.solution {D : D7} (PP : Formalism.L2.DIV.Pl D.host.E) {n : ℕ} {A : Matrix (Fin n) (Fin n) (EAf D)} (hA : IsIntM A)
    (h : IsUnit (redM PP A).det) : IsUnit (Formalism.L2.DIV.resS D.host.F PP ⟨A.det, det_mem hA⟩) := by
  have e1 : (⟨A.det, det_mem hA⟩ : Formalism.L2.Herm.intAf D.host.F D.host.E) = (liftI A hA).det := by
    apply Subtype.ext
    have key := RingHom.map_det (Formalism.L2.Herm.intAf D.host.F D.host.E).subtype (liftI A hA)
    rw [RingHom.mapMatrix_apply, liftI_map] at key
    exact key.symm
  have e2 := redM_map PP (liftI A hA)
  rw [liftI_map] at e2
  rw [e1, RingHom.map_det, RingHom.mapMatrix_apply, ← e2]
  exact h
end GlobalTheory.HalfUnit
