-- Prove2me | solution 1 for Formalism.L2.DIV.bc_colLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:29:58.626707+00:00
-- url     : https://prove2.me/submissions/1e111ad2-1353-459b-8a13-23b511c85a61

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Theorems.hex_7c.hex_c5.Thm_Formalism_L2_DIV_bc_bcLat_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] (j : K →+* K')
namespace Formalism.L2.DIV
theorem _root_.solution {n : ℕ} (B : GL (Fin n) K) : bcLat j (colLat B) = colLat (Formalism.UG.bc j B) := by
  unfold colLat
  rw [bc_bcLat_span, ← Set.range_comp]
  rfl
end Formalism.L2.DIV
