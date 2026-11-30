-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcS.OmDecompPf.projV_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:34:35.784987+00:00
-- url     : https://prove2.me/submissions/42fc3b3d-29d6-4743-b34b-fe67b0ba0095

import Mathlib
import Definitions.hex_75.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSSplitSk
import Definitions.hex_40.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RestrProdSt
import Definitions.hex_10.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RestrProdA
import Definitions.hex_64.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RestrProdG
import Definitions.hex_d2.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RpAbsHolds
import Definitions.hex_84.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RPGlue
import Definitions.hex_96.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FiniteOnCompacts
import Definitions.hex_23.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DetAdm
import Definitions.hex_d3.hex_32.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoNuFin
import Definitions.hex_bd.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoMeas
import Definitions.hex_f6.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_AdmCpt
import Definitions.hex_72.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSOmDecomp
import Theorems.hex_f7.hex_2c.Thm_PI_VolStabS_AdmissibleCompactSupport_crd_projV
import Theorems.hex_6d.hex_71.Thm_PI_VolStabS_PositiveNearLattice_eq_sum_crd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcS Formalism.L2.SG.Pf.NcS.OmDecompPf
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.Volumes Formalism.L2.SG.LocVol
  NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.SG.Pf.NcS.SplitSk
open PI.VolStabS.PositiveNearLattice PI.VolStabS.TopoNuFin
open scoped TensorProduct ENNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
namespace Formalism.L2.SG.Pf.NcS.OmDecompPf
theorem _root_.solution {d : ℕ} (b : Module.Basis (Fin d) F E) {a M : ℕ} {x y : Fin a → Fin M → Af F ⊗[F] E}
    (h : ∀ v, projV v x = projV v y) : x = y := by
  funext i j
  rw [eq_sum_crd b (Af F) (x i j), eq_sum_crd b (Af F) (y i j)]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine FiniteAdeleRing.ext (K := F) fun v => ?_
  have e1 := PI.VolStabS.AdmissibleCompactSupport.crd_projV b x v i j k
  have e2 := PI.VolStabS.AdmissibleCompactSupport.crd_projV b y v i j k
  rw [← e1, ← e2, h v]
end Formalism.L2.SG.Pf.NcS.OmDecompPf
