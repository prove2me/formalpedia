-- Prove2me | solution 3 for Formalism.L2.SG.Pf.VolPinAsm.Alin_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:53:38.591617+00:00
-- url     : https://prove2.me/submissions/ffe61d7d-cabf-4911-bc6d-2b2f1ac5ac76

import Mathlib
import Definitions.hex_a5.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_VolumeDictionaryLuDecomposition
import Definitions.hex_c4.hex_4a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IndexCocycleOrbits_PtEntryExists
import Definitions.hex_ed.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdmNPf
import Definitions.hex_05.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_91.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BlkOfOfPtEntry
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
open NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.PairVal Formalism.L2.SG.Pf.StabilizerIndexVolumes
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.VolPinAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (w : Point D.host.E (D.R.rS + 1)) (rdc : ℂ)
theorem solution (N : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) ℂ) (x : Formalism.L2.SG.RealObj.FreeE w → ℂ)
    (p : Formalism.L2.SG.RealObj.FreeE w) :
    Alin w rdc N x p = rdc ^ (p.1.2.1 - p.1.1.1) * (N⁻¹ * Yhat w rdc x * N) p.1.1 p.1.2 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Alin; try unfold rdc; try unfold Yhat; first | rfl | simp_all | ring | omega | grind | aesop)
