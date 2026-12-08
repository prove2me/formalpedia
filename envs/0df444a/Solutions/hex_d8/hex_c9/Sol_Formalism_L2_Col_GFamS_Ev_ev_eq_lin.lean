-- Prove2me | solution 1 for Formalism.L2.Col.GFamS.Ev.ev_eq_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:25:06.10828+00:00
-- url     : https://prove2.me/submissions/032aed1f-089b-487d-a45e-1c84023fec15

import Mathlib
import Definitions.hex_a9.hex_8a.Def_Formalism_LocalToGlobal_Columns_GFamEv
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Definitions.hex_c9.hex_ba.Def_Formalism_LocalToGlobal_Columns_GFamSEv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
open Formalism.L2.Col.GFamS
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.L2.Col.GFamS.Ev
variable {F : GFamS K} {σ : K →+* ℂ} (E : F.Ev σ)
namespace Formalism.L2.Col.GFamS.Ev
theorem _root_.solution (x : F.V) : E.ev x = E.lin fun i => σ (F.bV.repr x i) := by
  conv_lhs => rw [← F.bV.sum_repr x]
  rw [map_sum, lin, Fintype.linearCombination_apply]
  exact Finset.sum_congr rfl fun i _ => LinearMap.map_smulₛₗ E.ev _ _
end Formalism.L2.Col.GFamS.Ev
