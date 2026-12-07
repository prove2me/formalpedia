-- Prove2me | solution 1 for GlobalTheory.MixPer.Decomp.mem_radX_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:35:34.570114+00:00
-- url     : https://prove2.me/submissions/90f44e5a-d0db-4188-9f1c-fb6e5d5f77ba

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Theorems.hex_a2.hex_1b.Thm_GlobalTheory_MixPer_Decomp_flag_decomp
import Theorems.hex_96.hex_bc.Thm_GlobalTheory_MixPer_Decomp_mt_flag_jX
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_27.hex_d0.Thm_GlobalTheory_MixModel_HypDec_nB_jX
import Theorems.hex_7c.hex_d5.Thm_GlobalTheory_MixModel_HypDec_nB_mem_NFlag
import Theorems.hex_b8.hex_f1.Thm_GlobalTheory_MixModel_HypDec_nC_jX
import Theorems.hex_55.hex_3a.Thm_GlobalTheory_MixModel_HypDec_nC_mem_NFlag
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul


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
theorem _root_.solution {n : GA D S} : n ∈ radX d ↔ ∃ b c, n = d.nB b * d.nC c := by
  change n ∈ flagN d ⊓ fixer S d.jX ↔ _
  constructor
  · intro hn
    obtain ⟨hf, hx⟩ := Subgroup.mem_inf.1 hn
    obtain ⟨u, -, b, c, rfl⟩ := flag_decomp d hf
    have hx' : mt S (d.levi u * (d.nB b * d.nC c)) ⬝ d.jX = d.jX := hx
    rw [mt_flag_jX] at hx'
    have e : u.1 = 1 := by
      have := cancel₂ d.pX_jX u.1
      rw [hx', d.pX_jX, Matrix.one_mul] at this
      exact this.symm
    have : u = 1 := Units.ext e
    subst this
    exact ⟨b, c, by rw [map_one, one_mul]⟩
  · rintro ⟨b, c, rfl⟩
    refine Subgroup.mem_inf.2 ⟨mul_mem (d.nB_mem_NFlag b) (d.nC_mem_NFlag c), ?_⟩
    show mt S (d.nB b * d.nC c) ⬝ d.jX = d.jX
    rw [GlobalTheory.MixModel.mt_mul, Matrix.mul_assoc, d.nC_jX, d.nB_jX]
end GlobalTheory.MixPer.Decomp
