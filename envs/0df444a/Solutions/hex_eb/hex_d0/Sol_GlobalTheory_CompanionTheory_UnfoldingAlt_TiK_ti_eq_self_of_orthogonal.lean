-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnfoldingAlt.TiK.ti_eq_self_of_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:26.515817+00:00
-- url     : https://prove2.me/submissions/29bfd1a7-32d8-4bce-b4d3-0af8232503db

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_a2.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxCompactTransposeInvWeyl
import Theorems.hex_ac.hex_50.Thm_GroundTheory_Automorphic_FourierWhittaker_IsLastRowUnit_inv
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply



set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.TiK
open GroundTheory.Automorphic.Reduction (archCompact euclidNorm infAt_apply finAt_apply infAt_inv finAt_inv)
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.UnfoldingAlt.TiK
theorem _root_.solution {R : Type*} [CommRing R] (k : GL (Fin n) R)
    (h : k.val * k.valᵀ = 1) : ti k = k := by
  apply Units.ext
  change k.inv.transpose = k.val
  have h1 : k.inv = k.valᵀ := by
    calc k.inv = k.inv * (k.val * k.valᵀ) := by rw [h, mul_one]
      _ = k.valᵀ := by rw [← mul_assoc, k.inv_val, one_mul]
  rw [h1, Matrix.transpose_transpose]
end GlobalTheory.CompanionTheory.UnfoldingAlt.TiK
