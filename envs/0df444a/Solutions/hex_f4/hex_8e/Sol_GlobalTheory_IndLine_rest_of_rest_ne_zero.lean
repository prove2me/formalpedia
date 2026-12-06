-- Prove2me | solution 1 for GlobalTheory.IndLine.rest_of_rest_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:24:08.660514+00:00
-- url     : https://prove2.me/submissions/14d05648-9bda-422b-9a6c-9539c3bde717

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_f3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixPartEqBotOfLt
import Definitions.hex_f2.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionFockDegreeFormula
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_b4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerUpperFixedPart
import Theorems.hex_fb.hex_5b.Thm_GlobalTheory_RealLift_mem_SB_of_pureA_mem
import Theorems.hex_7a.hex_3c.Thm_GlobalTheory_RealLift_tens_eq_pureA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IndLine
namespace GlobalTheory.IndLine
theorem _root_.solution {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {g : SInf F κ} (hg : g ≠ 0)
    {r : (κ → AF F) → ℂ} (hr : Rest (evI F) (⇑g) r) (f : SInf F κ) : Rest (evI F) (⇑f) r := by
  refine ⟨hr.1, ?_⟩
  have hSB := GlobalTheory.RealLift.mem_SB_of_pureA_mem hg (GlobalTheory.RealLift.tens_eq_pureA (⇑g) hr.1 ▸ hr.2)
  rw [GlobalTheory.RealLift.tens_eq_pureA (⇑f) hr.1]
  exact Submodule.subset_span ⟨f, _, hSB, rfl⟩
end GlobalTheory.IndLine
