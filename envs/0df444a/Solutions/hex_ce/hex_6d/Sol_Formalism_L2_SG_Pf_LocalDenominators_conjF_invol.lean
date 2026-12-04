-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocalDenominators.conjF_invol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:42:00.196804+00:00
-- url     : https://prove2.me/submissions/cbe3fb8e-9a9d-424d-93bf-4fcb4fd3d9e5

import Mathlib
import Definitions.hex_89.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocalDenominators
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_b8.hex_93.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsBasisLocF
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_42.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_EmbeddingIntegerAlgebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocalDenominators
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.Pf.LocalDenominators
theorem _root_.solution (e : D.host.E) : D.conjF (D.conjF e) = e := by
  rw [D.conjF_eq, D.conjF_eq]
  exact D.embE.injective (by rw [D.embE_conj, D.embE_conj, star_star])
end Formalism.L2.SG.Pf.LocalDenominators
