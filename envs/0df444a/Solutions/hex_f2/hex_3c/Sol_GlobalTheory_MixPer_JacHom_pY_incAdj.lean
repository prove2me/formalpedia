-- Prove2me | solution 1 for GlobalTheory.MixPer.JacHom.pY_incAdj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T20:52:03.202686+00:00
-- url     : https://prove2.me/submissions/b09ec928-b088-462d-bdbd-4269fea716eb

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiActionTargetFlagUnipotentHomEquivariant
import Theorems.hex_2f.hex_f2.Thm_GlobalTheory_MixModel_HypDec_incAdj_apply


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
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.JacHom
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) {T T₀ : HSp D} {ρ : ℕ} (d : HypDec T T₀ ρ) (S : HSp D) (y : Mx D S.rank ρ)
namespace GlobalTheory.MixPer.JacHom
theorem _root_.solution : d.pY ⬝ d.incAdj S y = incA D (-D.host.xi0⁻¹) • (adj y ⬝ gA S) := by
  rw [d.incAdj_apply, d.incY_apply, ← Matrix.mul_assoc, d.pY_jY, Matrix.one_mul]
end GlobalTheory.MixPer.JacHom
