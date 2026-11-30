-- Prove2me | solution 1 for MIPStarRE.QPBT.uniformDistribution_map_projX_projZ
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-27T23:28:22.178299+00:00
-- url     : https://prove2.me/submissions/89f03c29-1423-4482-aca8-324cee9b42d5

-- Generated proof for MIPStarRE.QPBT.uniformDistribution_map_projX_projZ.
import Definitions.hex_34.hex_ec.Def_LIDT_MIPStarRE_LDT_Basic_AxisParallelLine
import Definitions.hex_2e.hex_d7.Def_LIDT_MIPStarRE_LDT_Basic_DiagonalLine
import Definitions.hex_b8.hex_85.Def_LIDT_MIPStarRE_LDT_Basic_Distribution
import Definitions.hex_b0.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_LinePolynomials
import Definitions.hex_3e.hex_8c.Def_LIDT_MIPStarRE_LDT_Basic_LowDegreePolynomial
import Definitions.hex_17.hex_1a.Def_LIDT_MIPStarRE_LDT_Basic_OpFamily
import Definitions.hex_a3.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_ParametersBase
import Definitions.hex_15.hex_b4.Def_LIDT_MIPStarRE_LDT_Basic_ParametersFiniteAnswers
import Definitions.hex_54.hex_25.Def_LIDT_MIPStarRE_LDT_Basic_QuantumState
import Definitions.hex_b4.hex_4e.Def_LIDT_MIPStarRE_LDT_CommutativityPoints_Defs
import Definitions.hex_73.hex_c7.Def_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Defs_Core
import Definitions.hex_a4.hex_6f.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Defs_Core
import Definitions.hex_ff.hex_c2.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Defs
import Definitions.hex_d2.hex_59.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Families
import Definitions.hex_15.hex_1b.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Interpolation
import Definitions.hex_42.hex_fd.Def_LIDT_MIPStarRE_LDT_Tactic_AvgCongr
import Definitions.hex_8a.hex_1f.Def_LIDT_MIPStarRE_LDT_Test_StrategyCore
import Definitions.hex_60.hex_a0.Def_QPBT_QPBT_Algebra_FieldBasis
import Definitions.hex_47.hex_17.Def_QPBT_QPBT_Combining_Defs
import Definitions.hex_b9.hex_d1.Def_QPBT_QPBT_Combining_DirectLowDegree_Geometry
import Definitions.hex_d4.hex_34.Def_QPBT_QPBT_Combining_Lines_SubLineExtended
import Definitions.hex_6b.hex_c7.Def_QPBT_QPBT_Games_DistributionAux
import Definitions.hex_16.hex_4a.Def_QPBT_QPBT_Test_PauliBasisTest
import Mathlib
import Mathlib.Analysis.MeanInequalitiesPow
import Theorems.hex_07.hex_57.Thm_MIPStarRE_QPBT_uniformDistribution_prod

namespace LIDT.MIPStarRE.LDT
end LIDT.MIPStarRE.LDT
namespace MIPStarRE.QPBT
end MIPStarRE.QPBT

/- Source helpers from QPBT/Combining/Lines/SubLineExtended.lean. -/
/-!
# Coordinate blocks of an extended point and of an extended direct sample

This module records the block decomposition used by the sampling procedure of
the sub-line lemma on the extended dimension.  A point of the extended space
is the tuple consisting of its two source point blocks and its two scalar
coordinates, and this decomposition is a bijection carrying the uniform law to
the uniform law; in particular the two source blocks of a uniform extended
point are independent and uniform.  The decomposition is linear, so it
commutes with the affine parameterization of a line, and it commutes with the
canonical identification of the extended scalar field with the source scalar
field.  The stored coordinate index of an extended direct sample splits along
the same three coordinate ranges.

## References

The decompositions support `lem:qld-sublines` in
blueprint `lem:qld-sublines`, whose source is
`references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:1063-1116`.
The coordinate blocks are those of `def:combine-map`, blueprint lines
445--480, paper lines 970--989.
-/

@[expose] public section

open scoped BigOperators

namespace MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT

noncomputable section

/-! ## Linearity of the coordinate blocks -/









/-! ## The coordinate blocks of an extended point -/



/-- The first block of the decomposition is the `X` block. -/
theorem extendedPointBlockEquiv_projX (P : _root_.MIPStarRE.QPBT.AdmissibleParams)
    (u : Fin (2 * P.m + 2) → _root_.MIPStarRE.QPBT.DirectScalarQ P.extendedDirectLd) :
    (_root_.MIPStarRE.QPBT.extendedPointBlockEquiv P u).1.1 = _root_.MIPStarRE.QPBT.projX u := by
  funext i
  rfl

/-- The second block of the decomposition is the `Z` block. -/
theorem extendedPointBlockEquiv_projZ (P : _root_.MIPStarRE.QPBT.AdmissibleParams)
    (u : Fin (2 * P.m + 2) → _root_.MIPStarRE.QPBT.DirectScalarQ P.extendedDirectLd) :
    (_root_.MIPStarRE.QPBT.extendedPointBlockEquiv P u).1.2 = _root_.MIPStarRE.QPBT.projZ u := by
  funext i
  rfl





/-- The block decomposition of an extended point carries the uniform law to
the uniform law.  Blueprint `lem:qld-sublines`, paper
`references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:1063-1116`. -/
theorem uniformDistribution_map_extendedPointBlockEquiv (P : _root_.MIPStarRE.QPBT.AdmissibleParams) :
    (_root_.LIDT.MIPStarRE.LDT.uniformDistribution
          (Fin (2 * P.m + 2) → _root_.MIPStarRE.QPBT.DirectScalarQ P.extendedDirectLd)).map
        (_root_.MIPStarRE.QPBT.extendedPointBlockEquiv P) =
      _root_.LIDT.MIPStarRE.LDT.uniformDistribution
        (((Fin P.m → _root_.MIPStarRE.QPBT.DirectScalarQ P.extendedDirectLd) ×
            (Fin P.m → _root_.MIPStarRE.QPBT.DirectScalarQ P.extendedDirectLd)) ×
          (Fin 2 → _root_.MIPStarRE.QPBT.DirectScalarQ P.extendedDirectLd)) :=
  _root_.MIPStarRE.QPBT.uniformDistribution_map_equiv _



/-! ## Transport to the source scalar field -/





/-! ## The blocks of an extended direct sample -/



/-! ## Compatibility data read off the coordinate blocks -/





end

end MIPStarRE.QPBT

/-!
# Coordinate blocks of an extended point and of an extended direct sample

This module records the block decomposition used by the sampling procedure of
the sub-line lemma on the extended dimension.  A point of the extended space
is the tuple consisting of its two source point blocks and its two scalar
coordinates, and this decomposition is a bijection carrying the uniform law to
the uniform law; in particular the two source blocks of a uniform extended
point are independent and uniform.  The decomposition is linear, so it
commutes with the affine parameterization of a line, and it commutes with the
canonical identification of the extended scalar field with the source scalar
field.  The stored coordinate index of an extended direct sample splits along
the same three coordinate ranges.

## References

The decompositions support `lem:qld-sublines` in
blueprint `lem:qld-sublines`, whose source is
`references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:1063-1116`.
The coordinate blocks are those of `def:combine-map`, blueprint lines
445--480, paper lines 970--989.
-/



open scoped BigOperators

open MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT



/-! ## Linearity of the coordinate blocks -/









/-! ## The coordinate blocks of an extended point -/

theorem solution (P : _root_.MIPStarRE.QPBT.AdmissibleParams) :
    (_root_.LIDT.MIPStarRE.LDT.uniformDistribution
          (Fin (2 * P.m + 2) → _root_.MIPStarRE.QPBT.DirectScalarQ P.extendedDirectLd)).map
        (fun u => (_root_.MIPStarRE.QPBT.projX u, _root_.MIPStarRE.QPBT.projZ u)) =
      _root_.MIPStarRE.QPBT.Distribution.prod
        (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (Fin P.m → _root_.MIPStarRE.QPBT.DirectScalarQ P.extendedDirectLd))
        (_root_.LIDT.MIPStarRE.LDT.uniformDistribution (Fin P.m → _root_.MIPStarRE.QPBT.DirectScalarQ P.extendedDirectLd)) := by
  have hfun :
      (fun u : Fin (2 * P.m + 2) → _root_.MIPStarRE.QPBT.DirectScalarQ P.extendedDirectLd =>
          (_root_.MIPStarRE.QPBT.projX u, _root_.MIPStarRE.QPBT.projZ u)) =
        fun u => (_root_.MIPStarRE.QPBT.extendedPointBlockEquiv P u).1 := by
    funext u
    rw [Prod.ext_iff]
    exact ⟨(_root_.MIPStarRE.QPBT.extendedPointBlockEquiv_projX P u).symm,
      (_root_.MIPStarRE.QPBT.extendedPointBlockEquiv_projZ P u).symm⟩
  rw [hfun, ← _root_.MIPStarRE.QPBT.Distribution.map_map _ (_root_.MIPStarRE.QPBT.extendedPointBlockEquiv P) Prod.fst,
    _root_.MIPStarRE.QPBT.uniformDistribution_map_extendedPointBlockEquiv,
    _root_.MIPStarRE.QPBT.uniformDistribution_map_fst, _root_.MIPStarRE.QPBT.uniformDistribution_prod]
