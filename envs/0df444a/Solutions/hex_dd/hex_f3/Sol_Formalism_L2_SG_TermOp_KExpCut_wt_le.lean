-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.KExpCut.wt_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:07:11.491143+00:00
-- url     : https://prove2.me/submissions/5cd9a336-6907-4c56-bb53-daa6952c8868

import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpStmt
import Definitions.hex_54.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GGMirabolicInhab
import Definitions.hex_d4.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpInhab
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_5d.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PoincareSeriesInner
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.KExpCut
open Formalism.L2.SG.TermOp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
  (TR : TypedRed X) (cs : ColSys X u what₂) (cs' : ColSys X u' rows') (FdN FdN' : Set X.B.I.Ginf)
namespace Formalism.L2.SG.TermOp.KExpCut
theorem _root_.solution (t : GTerm X u u' F0 F0' what₂ rows') :
    |wt t| ≤ ∑ Λ ∈ what₂, ∑ Λ' ∈ rows', Real.sqrt (wRow D F0 Λ * wRow D F0' Λ') := by
  rw [abs_of_nonneg (show 0 ≤ wt t from Real.sqrt_nonneg _)]
  calc wt t = Real.sqrt (wRow D F0 t.lam * wRow D F0' t.lam') := rfl
    _ ≤ ∑ Λ' ∈ rows', Real.sqrt (wRow D F0 t.lam * wRow D F0' Λ') :=
        Finset.single_le_sum (f := fun Λ' => Real.sqrt (wRow D F0 t.lam * wRow D F0' Λ'))
          (fun _ _ => Real.sqrt_nonneg _) t.mem'
    _ ≤ _ := Finset.single_le_sum (f := fun Λ => ∑ Λ' ∈ rows', Real.sqrt (wRow D F0 Λ * wRow D F0' Λ'))
          (fun _ _ => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) t.mem
end Formalism.L2.SG.TermOp.KExpCut
