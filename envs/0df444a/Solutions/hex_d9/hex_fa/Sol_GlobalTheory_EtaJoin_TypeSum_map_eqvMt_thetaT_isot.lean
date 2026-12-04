-- Prove2me | solution 1 for GlobalTheory.EtaJoin.TypeSum.map_eqvMt_thetaT_isot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T21:01:43.282695+00:00
-- url     : https://prove2.me/submissions/721161d0-1e00-4a0b-add5-cb496d530f4e

import Mathlib
import Definitions.hex_31.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RowsExhaust
import Definitions.hex_5b.hex_86.Def_Formalism_LocalToGlobal_GaloisLevelStructure_Checks
import Definitions.hex_10.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OrthKerEqRangeAdjoint
import Theorems.hex_b1.hex_03.Thm_GlobalTheory_EtaJoin_TypeSum_map_eqvMt_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef NumberField IsDedekindDomain GlobalTheory.EtaJoin
noncomputable section
open GlobalTheory GlobalTheory.EtaJoin GlobalTheory.EtaJoin.TypeSum
variable {D : D7}
namespace GlobalTheory.EtaJoin.TypeSum
theorem _root_.solution {μ μ' : D.what₂.Tup} {j j' : ℕ} (hμ : μ' = μ) (hj : j' = j) (σ : D.what₂.FT) :
    ((D.what₂.isot j' σ).map (D.what₂.thetaT μ' j')).map (eqvMt hμ hj).toLinearMap =
      (D.what₂.isot j σ).map (D.what₂.thetaT μ j) := by
  subst hμ; subst hj; exact map_eqvMt_self _ _ _
end GlobalTheory.EtaJoin.TypeSum
