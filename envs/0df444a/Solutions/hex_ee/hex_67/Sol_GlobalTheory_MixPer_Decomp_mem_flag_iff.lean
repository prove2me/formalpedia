-- Prove2me | solution 1 for GlobalTheory.MixPer.Decomp.mem_flag_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:35:36.168048+00:00
-- url     : https://prove2.me/submissions/b423f43c-df56-42a8-9987-a03113b1c0eb

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Theorems.hex_a2.hex_1b.Thm_GlobalTheory_MixPer_Decomp_flag_decomp
import Theorems.hex_d1.hex_76.Thm_GlobalTheory_MixModel_HypDec_levi_mem_NFlag
import Theorems.hex_7c.hex_d5.Thm_GlobalTheory_MixModel_HypDec_nB_mem_NFlag
import Theorems.hex_55.hex_3a.Thm_GlobalTheory_MixModel_HypDec_nC_mem_NFlag


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.Decomp
variable {D : D7} {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
namespace GlobalTheory.MixPer.Decomp
theorem _root_.solution {n : GA D S} : n ∈ flagN d ↔ ∃ u ∈ UX D ρ, ∃ b c, n = d.levi u * (d.nB b * d.nC c) := by
  refine ⟨flag_decomp d, ?_⟩
  rintro ⟨u, hu, b, c, rfl⟩
  exact mul_mem (d.levi_mem_NFlag hu) (mul_mem (d.nB_mem_NFlag b) (d.nC_mem_NFlag c))
end GlobalTheory.MixPer.Decomp
