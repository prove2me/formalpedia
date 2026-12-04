-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Rw.NumDef.exists_jM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:04:43.95702+00:00
-- url     : https://prove2.me/submissions/11c0d12f-7212-47af-a0c7-800674bf43c9

import Definitions.hex_16.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTupleAlt
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_de.hex_f4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowE
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodFactorisationScalarReferenceTupleEqOne
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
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
theorem _root_.solution (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (a : D.what₂.Mj j → D.what₂.LL) :
    ∃ x, X.jM j x = ∑ v ∈ (D.what₂.MjLat j).gen, D.what₂.embLL (a v) • v := by
  refine Finset.sum_induction _ (fun z => ∃ x, X.jM j x = z) ?_ ?_ ?_
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, map_add _ _ _⟩
  · exact ⟨0, map_zero _⟩
  · intro v hv
    obtain ⟨x, hx⟩ := X.MjLat_sub j h1 h2 v hv
    exact ⟨a v • x, by rw [LinearMap.map_smulₛₗ, hx]⟩
end GlobalTheory.Mem.R3.Rw.NumDef
