-- Prove2me | solution 1 for CVQKD.VirtualSymmetry.crossMap_eveBra_include
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:23:35.44974+00:00
-- url     : https://prove2.me/submissions/c445e603-bde7-40dc-a4f7-9e7ccd59740e

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_b9.hex_2d.Def_CVQKD_Purification_PhysicalOperators
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_a4.hex_eb.Def_CVQKD_TraceClass_Choi
import Definitions.hex_02.hex_37.Def_CVQKD_TraceClass_Isometry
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

/-- Restricting the actual optical bra to an AB photon cutoff gives exactly
the finite bra with the unchanged optical-vector coefficients. -/
private theorem eveBra_cutoffInclude {M : Type*} [Fintype M] [DecidableEq M]
    (K : ℕ) (x : Space M) :
    eveBra (E := E) x ∘L (eveCutoffInclude K).toContinuousLinearMap =
      finiteBra (fun a : CutoffIndex M K => x a.val) := by
  ext v
  change eveBra x (∑ a : CutoffIndex M K, lp.single 2 a.val (v a)) = _
  simp only [map_sum, finiteBra_apply]
  apply Finset.sum_congr rfl
  intro a _
  convert! eveBra_single (E := E) x a.val (v a) using 1
  congr 1
  apply lp.ext
  funext d
  by_cases hd : d = a.val <;> simp [lp.single_apply, hd]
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

theorem solution {M : Type*} [Fintype M] [DecidableEq M]
    (K : ℕ) (x : Space M) (T : TC (Blocks (CutoffIndex M K) E)) :
    crossMap (eveBra x) (eveBra x) (includeEve K T) =
      crossMap (finiteBra (fun a : CutoffIndex M K => x a.val))
        (finiteBra (fun a : CutoffIndex M K => x a.val)) T := by
  rw [includeEve, crossMap_comp, eveBra_cutoffInclude]
