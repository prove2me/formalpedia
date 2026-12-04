-- Prove2me | solution 1 for GlobalTheory.JointHarm.MultiOp.mem_KC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:00:53.694645+00:00
-- url     : https://prove2.me/submissions/edbefc53-9a25-4395-a074-51a289c0c231

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_51.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemUJsetOfKset
import Definitions.hex_09.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOperatorLowestWeightHolomorphicKTypeStatement
import Definitions.hex_25.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowestKTypeLeSmoothVectorsStatement
import Definitions.hex_23.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicFamilyLowLieAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.JointHarm
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.MultiOp
variable {n : ℕ}
namespace GlobalTheory.JointHarm.MultiOp
theorem _root_.solution {ε : Fin n → Bool} {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Formalism.REAL.Kset ε) :
    k ∈ GlobalTheory.Dec.KC ε := by
  obtain ⟨hu, hc⟩ := hk
  exact ⟨⟨Unitary.toUnits ⟨k, hu⟩, rfl⟩, hc⟩
end GlobalTheory.JointHarm.MultiOp
