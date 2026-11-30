-- Prove2me | solution 1 for GlobalTheory.Orb.starFn_mem_SB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:19:11.532149+00:00
-- url     : https://prove2.me/submissions/a656618a-5cbd-4e2b-ab5b-946bd11274bb

import Mathlib
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentralIdempotentIrreducibleCharacterProps
import Definitions.hex_f4.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ContinuousOfMemCcSmooth
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_42.hex_2e.Thm_GlobalTheory_AutomorphicL2Unitary_hasCompactSupport_starFn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.SplitWeil
open scoped ENNReal NNReal Topology Pointwise ComplexConjugate ContDiff InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {f f' f'' : G → ℂ}
namespace GlobalTheory.Orb
theorem _root_.solution (h : f ∈ SB G) : starFn f ∈ SB G :=
  ⟨(h.1.comp_continuous continuous_inv).comp conj, hasCompactSupport_starFn h.2⟩
end GlobalTheory.Orb
