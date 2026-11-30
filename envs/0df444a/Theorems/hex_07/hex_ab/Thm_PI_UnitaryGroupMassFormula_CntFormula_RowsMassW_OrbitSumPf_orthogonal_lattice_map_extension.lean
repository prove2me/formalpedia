-- Prove2me | Theorems.hex_07.hex_ab.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_OrbitSumPf_orthogonal_lattice_map_extension
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.OrbitSumPf.orthogonal_lattice_map_extension
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:27:35.503827+00:00
-- url     : https://prove2.me/theorems/07ab9d1f-ce70-54e6-bc04-5554af763413
-- title:
--   Orbit Sum Pf: orthogonal lattice map extension
-- statement:
--   The Orbit Sum Pf construction uses the orthogonal lattice map extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/OrthogonalLatticeMapExtension.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/OrthogonalLatticeMapExtension.lean#L68-L70

import Mathlib
import Definitions.hex_7b.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OrthogonalLatticeSameGenus
import Definitions.hex_04.hex_a9.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_FiniteRepSetOfOrtho
import Definitions.hex_f2.hex_1a.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_AutSubApplyMem
import Definitions.hex_a1.hex_38.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsSmulMem
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_ed.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OrthogonalLatticeMapExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
open Formalism.HermitianLattices.Ext.L3
open PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.OrbitSumPf
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {V1 : Type} [AddCommGroup V1] [Module K V1] [FiniteDimensional K V1] [Module (𝓞 K) V1]
  [IsScalarTower (𝓞 K) K V1]
variable {h1 : V1 →ₗ⋆[K] V1 →ₗ[K] K} {z : V1}
variable (hz0 : h1 z z ≠ 0)

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.OrbitSumPf.orthogonal_lattice_map_extension (a : wPerp h1 z ≃ₗ[K] wPerp h1 z) (M : Submodule (𝓞 K) V1) :
    l0 h1 z (Formalism.HermitianLatticesTheory.gmap (SplitBAux.extOf (split h1 z hz0) a) M) = Formalism.HermitianLatticesTheory.gmap a (l0 h1 z M) := by sorry
