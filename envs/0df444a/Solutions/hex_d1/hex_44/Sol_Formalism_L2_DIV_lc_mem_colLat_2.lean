-- Prove2me | solution 2 for Formalism.L2.DIV.lc_mem_colLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:05:05.954674+00:00
-- url     : https://prove2.me/submissions/2fabc6d3-9e61-414a-ae6c-3dbc2e3b2736

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4b.hex_36.Def_Lemmata_GeneralBFactSecondBisAlt_Imports
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Theorems.hex_16.hex_d6.Thm_Formalism_L2_DIV_lc_mem_colLat_one
import Theorems.hex_77.hex_8a.Thm_Formalism_L2_DIV_lc_colLat_eq_gLat
import Theorems.hex_09.hex_1d.Thm_Formalism_L2_DIV_lc_mem_gLat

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
open Formalism.BasicNotions Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (B : GL (Fin n) K) (x : Fin n → K) :
    x ∈ colLat B ↔ ∀ a, (((B⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ x) a ∈ (1 : Submodule (𝓞 K) K) := by
  rw [lc_colLat_eq_gLat, lc_mem_gLat, lc_mem_colLat_one]
end Formalism.L2.DIV
