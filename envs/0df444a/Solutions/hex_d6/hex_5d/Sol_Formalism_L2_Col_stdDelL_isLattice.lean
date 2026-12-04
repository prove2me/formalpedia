-- Prove2me | solution 1 for Formalism.L2.Col.stdDelL_isLattice
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T18:01:04.32121+00:00
-- url     : https://prove2.me/submissions/4b13c29b-e5c6-4115-8bd9-16181558093e

import Mathlib
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_b1.hex_4b.Def_Formalism_LocalToGlobal_Columns_BrzColLatOneLattice
import Theorems.hex_98.hex_78.Thm_Formalism_L2_Col_stdDelL_eq
import Theorems.hex_c8.hex_43.Thm_Formalism_L2_DIV_nabDelLattice
import Theorems.hex_67.hex_99.Thm_GlobalTheory_DualWeyl_isLattice_colLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality
variable (K : Type) [Field K] [NumberField K] [StarRing K] {n : ℕ} (lam : DomWeight n)

theorem solution : Submodule.IsLattice K (stdDelL K lam) := by
  rw [Formalism.L2.Col.stdDelL_eq]
  exact (nabDelLattice (K := K) (ι := Unit) (n := n) (lam := oneW lam)
    (M := fun _ => colLat (1 : GL (Fin n) K)) (fun _ => GlobalTheory.DualWeyl.isLattice_colLat 1)).2
