-- Prove2me | solution 1 for CVQKD.VirtualSymmetry.finiteBra_amplification
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:23:21.587672+00:00
-- url     : https://prove2.me/submissions/78a1a593-db83-47ef-adbb-715ba45e993b

import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_b9.hex_2d.Def_CVQKD_Purification_PhysicalOperators
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_a4.hex_eb.Def_CVQKD_TraceClass_Choi
import Definitions.hex_02.hex_37.Def_CVQKD_TraceClass_Isometry
import Definitions.hex_3e.hex_4c.Def_CVQKD_TraceClass_LocalAction
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_2d.hex_c3.Def_CVQKD_VirtualSymmetry_MeasuredFiniteBra

noncomputable section

section
/-! Exact finite-coordinate contraction of the actual retained optical bra.
All coefficients are literal complex conjugates of the measured vector, and
the output Hilbert space may have arbitrary dimension and operator rank. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.Purification CVQKD.Fock CVQKD.Heterodyne ContinuousLinearMap
variable {I L E : Type*} [Fintype I] [Fintype L]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The exact finite matrix-unit expansion of a measured operator. -/
private theorem crossMap_finiteBra (x : I → ℂ) (T : TC (Blocks I E)) :
    crossMap (finiteBra x) (finiteBra x) T =
      ∑ a, ∑ b, (conj (x a) * x b) • block T a b := by
  have h := block_localCross (fun (_ : Unit) i => conj (x i))
    (fun (_ : Unit) i => conj (x i)) T () ()
  change crossMap (coord (I := Unit) (F := E) ()) (coord (I := Unit) (F := E) ())
    (crossMap (liftMatrix (F := E) (fun (_ : Unit) i => conj (x i)))
      (liftMatrix (F := E) (fun (_ : Unit) i => conj (x i))) T) = _ at h
  rw [crossMap_comp] at h
  simpa only [finiteBra, starRingEnd_self_apply] using h
end CVQKD.VirtualSymmetry
end

/-! Exact finite-coordinate contraction of the actual retained optical bra.
All coefficients are literal complex conjugates of the measured vector, and
the output Hilbert space may have arbitrary dimension and operator rank. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
open CVQKD
open CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.Purification CVQKD.Fock CVQKD.Heterodyne ContinuousLinearMap
variable {I L E : Type*} [Fintype I] [Fintype L]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [Fintype I]

theorem solution (x : L → ℂ) (R : Matrix I I ℂ →ₗ[ℂ] TC E)
    (X : Matrix (L × I) (L × I) ℂ) :
    crossMap (finiteBra x) (finiteBra x) (amplification R X) = R (finiteContraction x X) := by
  rw [crossMap_finiteBra]
  simp only [block_amplification, finiteContraction, map_sum, map_smul]
