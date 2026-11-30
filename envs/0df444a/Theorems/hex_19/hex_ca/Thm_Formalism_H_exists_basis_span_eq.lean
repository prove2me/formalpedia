-- Prove2me | Theorems.hex_19.hex_ca.Thm_Formalism_H_exists_basis_span_eq
-- name    : Formalism.H.exists_basis_span_eq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T17:08:53.093777+00:00
-- url     : https://prove2.me/theorems/19ca1df8-c971-49df-be19-fbcc0b2be7be
-- title:
--   H: exists basis span eq
-- statement:
--   The H construction uses the exists basis span eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LatticeTheta/LatticeThetaProofs/DualLattice.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LatticeTheta/LatticeThetaProofs/DualLattice.lean#L33-L39

import Definitions.hex_07.hex_46.Def_Formalism_LatticeTheta_Statement
import Definitions.hex_fa.hex_74.Def_Formalism_LatticeTheta_LatticeThetaProofs_DualLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.H
universe u
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [FiniteDimensional ℝ V]

theorem Formalism.H.exists_basis_span_eq (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∃ (ι : Type u) (_ : Fintype ι) (_ : DecidableEq ι) (e : Module.Basis ι ℝ V),
      Submodule.span ℤ (Set.range e) = Λ := by sorry
