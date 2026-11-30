-- Prove2me | solution 1 for Formalism.L2.SG.Pf.G7.glueExists_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:02:31.786982+00:00
-- url     : https://prove2.me/submissions/4b377fa9-0e49-44c5-ba6d-0f3995cd20d7

import Mathlib
import Definitions.hex_d4.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GlueExistsOfOf
import Definitions.hex_80.hex_3a.Def_Formalism_HermitianLattices_HermitianLatticesProofs_TraceReal
import Definitions.hex_22.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GlueExistsOfLocal
import Theorems.hex_f1.hex_0e.Thm_Formalism_L2_SG_Pf_G7_badFinite
import Theorems.hex_86.hex_63.Thm_Formalism_L2_SG_Pf_G7_glueExists_of_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.G7
open Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt
variable {K F V : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F]
  [Algebra F K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace Formalism.L2.SG.Pf.G7
theorem _root_.solution (hloc : GlueLocal) : GlueExists :=
  glueExists_of_of hloc badFinite
end Formalism.L2.SG.Pf.G7
