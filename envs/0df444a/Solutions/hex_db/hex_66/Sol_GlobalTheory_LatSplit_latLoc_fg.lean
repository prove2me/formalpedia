-- Prove2me | solution 1 for GlobalTheory.LatSplit.latLoc_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:20:22.084659+00:00
-- url     : https://prove2.me/submissions/9dafa588-4c43-412e-b429-53748ce3f0f3

import Mathlib
import Definitions.hex_31.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RowsExhaust
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Definitions.hex_31.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeneralizedEigenPartProjectorMemHeckeAlgebraStatement
import Definitions.hex_eb.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralFormLatticeEqSumLocalisedLattices
import Theorems.hex_ac.hex_77.Thm_GlobalTheory_LatSplit_genSet_props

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
open GlobalTheory GlobalTheory.LatSplit
variable {D : D7} {M : MtFam D}
namespace GlobalTheory.LatSplit
theorem _root_.solution (B : NLocBase D M) (j : ℕ) (w : D.what₂.places.Pl) : (latLoc B j w).FG :=
  Submodule.fg_span ((genSet_props (D := D) j w).1.image _)
end GlobalTheory.LatSplit
