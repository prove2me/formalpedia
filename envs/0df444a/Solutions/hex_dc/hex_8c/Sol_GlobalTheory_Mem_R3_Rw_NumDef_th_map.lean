-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Rw.NumDef.th_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:31:36.944749+00:00
-- url     : https://prove2.me/submissions/738975b5-13a2-4be9-89bc-4c7af9eeb9a6

import Definitions.hex_16.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTupleAlt
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_de.hex_f4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowE
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodFactorisationScalarReferenceTupleEqOne
import Theorems.hex_e0.hex_7e.Thm_GlobalTheory_Mem_R3_Rw_NumDef_exists_jM
import Theorems.hex_8e.hex_e1.Thm_GlobalTheory_Mem_R3_Rw_NumDef_jM_mem_rng
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Rw.NumDef
attribute [local instance] modMj modLL
variable (D : D7) (X : DivX D)
namespace GlobalTheory.Mem.R3.Rw.NumDef
theorem _root_.solution (μ : D.what₂.Tup) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) :
    (Idx.thTj X μ j).map (jMO D X j) = thCan D.what₂ μ j := by
  ext z
  constructor
  · rintro ⟨y, ⟨x, hx, hxy⟩, rfl⟩
    exact ⟨jM_mem_rng D X j h1 h2 y, x, hx, hxy⟩
  · rintro ⟨⟨a, ha⟩, x, hx, hxz⟩
    obtain ⟨y, hy⟩ := exists_jM D X j h1 h2 a
    refine ⟨y, ⟨x, hx, ?_⟩, ?_⟩
    · rw [hy, ← ha, hxz]
    · show X.jM j y = z
      rw [hy, ← ha]
end GlobalTheory.Mem.R3.Rw.NumDef
