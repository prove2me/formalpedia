-- Prove2me | solution 1 for GlobalTheory.MixPer.JacHom.pY_inv_incAdj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T20:57:58.072676+00:00
-- url     : https://prove2.me/submissions/0ec7464f-d0c5-448f-8443-fe4ea83c4a3d

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiActionTargetFlagUnipotentHomEquivariant
import Theorems.hex_70.hex_75.Thm_GlobalTheory_MixPer_JacHom_mul_strictUp_eq_zero
import Theorems.hex_f2.hex_3c.Thm_GlobalTheory_MixPer_JacHom_pY_incAdj
import Theorems.hex_71.hex_c5.Thm_GlobalTheory_MixPer_JacHom_pY_mt_inv
import Theorems.hex_08.hex_5b.Thm_Formalism_BasicNotions_DV_exists_blocks
import Theorems.hex_54.hex_ee.Thm_GlobalTheory_AutFunCompare_adj_mul
import Theorems.hex_11.hex_9a.Thm_GlobalTheory_FockCompare_IsCart_adj_mul
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_e5.hex_6f.Thm_GlobalTheory_MixModel_adj_zero
import Theorems.hex_71.hex_8d.Thm_GlobalTheory_MixPer_exists_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.adj_mul
attribute [local simp] GlobalTheory.MixModel.adj_zero



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.JacHom
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) {T T₀ : HSp D} {ρ : ℕ} (d : HypDec T T₀ ρ) (S : HSp D) (y : Mx D S.rank ρ)
namespace GlobalTheory.MixPer.JacHom
theorem _root_.solution (hy : ∀ u ∈ UX D ρ, y ⬝ u.1 = y) {n : GA D T} (hn : n ∈ flagN d) :
    d.pY ⬝ (mt T n⁻¹ ⬝ d.incAdj S y) = d.pY ⬝ d.incAdj S y := by
  obtain ⟨U, b, hU, h1, -⟩ := exists_blocks d hn
  have hyU := mul_strictUp_eq_zero hy hU
  have e := pY_mt_inv d h1
  have e2 : d.pY ⬝ (mt T n⁻¹ ⬝ d.incAdj S y) = d.pY ⬝ d.incAdj S y + adj U ⬝ (d.pY ⬝ d.incAdj S y) := by
    rw [← Matrix.mul_assoc, e, Matrix.add_mul, Matrix.mul_assoc]
  have e3 : adj U ⬝ (d.pY ⬝ d.incAdj S y) = 0 := by
    rw [pY_incAdj, Matrix.mul_smul, ← Matrix.mul_assoc (adj U), ← adj_mul y U, hyU, adj_zero, Matrix.zero_mul, smul_zero]
  rw [e2, e3, add_zero]
end GlobalTheory.MixPer.JacHom
