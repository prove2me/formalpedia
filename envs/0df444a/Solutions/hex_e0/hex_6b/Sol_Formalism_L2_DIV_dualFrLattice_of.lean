-- Prove2me | solution 1 for Formalism.L2.DIV.dualFrLattice_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:35:30.568647+00:00
-- url     : https://prove2.me/submissions/dd1fae2a-b8a3-40a3-b1ee-2be513a94701

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Theorems.hex_2d.hex_d1.Thm_Formalism_L2_DIV_du_tl_lattice
import Theorems.hex_24.hex_d8.Thm_Formalism_L2_DIV_du_dualFr_lattice
import Theorems.hex_42.hex_3b.Thm_Formalism_L2_DIV_du_gLat_lattice
import Theorems.hex_84.hex_73.Thm_Formalism_L2_DIV_du_hdualFr_eq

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
namespace Formalism.L2.DIV
theorem _root_.solution (hBA : BasisAtEx) : DualFrLattice := by
  intro K _ _ _ n G M hG hM
  refine ⟨du_dualFr_lattice hBA M hM, ?_⟩
  have hu : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).2 hG
  have := du_hdualFr_eq hu.unit M
  rw [IsUnit.unit_spec] at this
  rw [this]
  exact du_gLat_lattice _ _ (du_dualFr_lattice hBA _ (du_tl_lattice _ M hM))
end Formalism.L2.DIV
