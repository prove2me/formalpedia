-- Prove2me | solution 1 for Formalism.L2.Col.roundPk_isLattice
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T04:39:18.919504+00:00
-- url     : https://prove2.me/submissions/a7c9b202-6c84-43a5-a667-391423df76d1

import Mathlib
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_5d.hex_09.Def_Formalism_LocalToGlobal_Columns_RamifiedOperatorsNonvacuous
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Theorems.hex_52.hex_99.Thm_Formalism_L2_DIV_dualFrLattice
import Theorems.hex_c8.hex_43.Thm_Formalism_L2_DIV_nabDelLattice
import Theorems.hex_11.hex_ff.Thm_Formalism_L2_DIV_tauLatLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
variable {X : Fields}
theorem solution {n : ℕ} (lam : X.Tau → DomWeight n) {D : Type} (L : D → Submodule (𝓞 X.E) (Sp X.E n)) (d : D)
    (hL : Submodule.IsLattice X.E (L d)) :
    Submodule.IsLattice X.K ((roundPk X lam L).Nab d) ∧ Submodule.IsLattice X.K ((roundPk X lam L).Del d) := by
  exact nabDelLattice X.K X.Tau n lam _ fun τ =>
    (dualFrLattice X.K n 1 _ (by simp) (tauLatLattice X.E X.K X.Tau n X.emb τ (L d) hL)).1
