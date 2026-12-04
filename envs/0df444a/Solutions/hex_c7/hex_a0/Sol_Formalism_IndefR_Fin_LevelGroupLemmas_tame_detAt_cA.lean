-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.tame_detAt_cA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:16:01.207264+00:00
-- url     : https://prove2.me/submissions/9c2248de-b669-4a06-b799-9a2d1f2387fb

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_fe.hex_1a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TameAtOne
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Mathlib.NumberTheory.NumberField.ClassNumber
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Theorems.hex_27.hex_9f.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_tame_detAt
import Theorems.hex_16.hex_f2.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_chi_cA
import Theorems.hex_db.hex_db.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_detAt_cA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
set_option maxHeartbeats 1000000
namespace Formalism.IndefR.Fin.LevelGroupLemmas
theorem _root_.solution {e : AE D} {PP : Formalism.L2.DIV.Pl D.host.E} (hPP : Formalism.L2.NTheta.IsIdemAt e PP) (V : HSp D)
    {g : GA D V} {β : GL (Fin V.rank) (Lev.EAf D)} (hg : Lev.finE V g ∈ Formalism.L2.DIV.St β) {χ : (AE D)ˣ →* Circle}
    {c : (Formalism.L2.DIV.kP PP)ˣ →* ℂˣ} {k : ℤ} {n : ℕ} (hT : TameAt e PP χ c k) (hR : ResEta D χ n) :
    ((χ (detAt (cA D e) V g) : Circle) : ℂ) =
      ((c (Matrix.GeneralLinearGroup.det (Formalism.L2.DIV.redFn β PP (Lev.finE V g))) : ℂˣ) : ℂ) ^ k := by
  have hginv : Lev.finE V g⁻¹ ∈ Formalism.L2.DIV.St β := by rw [map_inv]; exact inv_mem hg
  rw [detAt_cA hPP.1.1, chi_cA hR, Circle.coe_inv, tame_detAt hPP V hginv hT, map_inv,
    Formalism.L2.DIV.redFn_inv hg PP, map_inv, map_inv, Units.val_inv_eq_inv_val, _root_.inv_zpow, inv_inv]
end Formalism.IndefR.Fin.LevelGroupLemmas
