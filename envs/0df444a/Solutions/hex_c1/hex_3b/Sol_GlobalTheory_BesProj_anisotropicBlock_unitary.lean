-- Prove2me | solution 1 for GlobalTheory.BesProj.anisotropicBlock_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:28:12.108919+00:00
-- url     : https://prove2.me/submissions/b3fae04f-c987-4ecf-b3d6-28491b09cb8b

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselFlagStabilizerAnisotropicBlockExists
import Theorems.hex_1b.hex_9f.Thm_GlobalTheory_BesProj_besGrp_le_goodSub
import Theorems.hex_c0.hex_8f.Thm_GlobalTheory_BesProj_bessel_flag_stabilizer_anisotropic_block_exists
import Theorems.hex_03.hex_26.Thm_GlobalTheory_BesProj_pA_emb_jA
import Theorems.hex_a6.hex_e7.Thm_GlobalTheory_MixModel_mt_unitary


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
open GlobalTheory GlobalTheory.BesProj
variable {D : D7} {S S₀ A L : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (o : OrthDec S₀ A L)
namespace GlobalTheory.BesProj
theorem _root_.solution {g : GA D S} (hg : g ∈ (flagN d ⊔ (embA d o).range : Subgroup (GA D S))) :
    adj (matP d o g) * (gA A * matP d o g) = gA A := by
  obtain ⟨h, -, hh⟩ := bessel_flag_stabilizer_anisotropic_block_exists d o (besGrp_le_goodSub d o hg)
  rw [matP, hh, pA_emb_jA]
  exact mt_unitary A h
end GlobalTheory.BesProj
