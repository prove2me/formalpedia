-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.CurveTies.omTied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:05:21.823552+00:00
-- url     : https://prove2.me/submissions/ef31f8b6-a75a-42fa-8d09-c6feb3e4852a

import Definitions.hex_3e.hex_fd.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkPk
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_f8.hex_85.Def_Formalism_LocalToGlobal_HermitianColumns_StarConj
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_c7.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_Lemmas
import Definitions.hex_01.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfFlags
import Definitions.hex_a0.hex_67.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesOm
import Definitions.hex_bc.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesTh
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Definitions.hex_5d.hex_70.Def_Formalism_LocalToGlobal_GlobalTheory_PlacesP
import Definitions.hex_b2.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfHermitian
import Definitions.hex_61.hex_4a.Def_Formalism_LocalToGlobal_GlobalTheory_GlobalReductionOfCompatibleFamily
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.Lnk NumberField
attribute [instance] CurveObj.nf
namespace Formalism.L2.GlobalTheoryTheory
namespace CurveTies
theorem _root_.solution {D : D7} {K : CurveObj D} (h : CurveTies D K)
    (hD : TaylorLogMetric.DataIn D (TaylorLogMetric.tor0 D D.host.ccK K.δ) K.M) : OmegaCompatible D K.δ :=
  ⟨K.M, K.nf, K.eL, K.emb, hD, fun τ => ⟨K.d τ, K.gen τ, fun s => h.om τ s⟩⟩
end CurveTies
end Formalism.L2.GlobalTheoryTheory
