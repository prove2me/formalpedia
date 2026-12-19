-- Prove2me | solution 1 for UpperTheory.V.Cj.A.Idx.smul_j
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:47:45.28758+00:00
-- url     : https://prove2.me/submissions/dc15f03b-eee6-4bb2-8110-3a26c5e6336a

import Definitions.hex_3d.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PairFactsAlt
import Definitions.hex_42.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_IntegralityGoodReduction
import Definitions.hex_99.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_PartitionSolutions_SplitFacts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af UpperTheory.V.Lit UpperTheory.V.Lit.Dr UpperTheory.V.Lit.Geo
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.Cj UpperTheory.V.Cj.A
namespace UpperTheory.V.Cj.A
namespace Idx
theorem _root_.solution {Γ J : Type} [Group Γ] (γ : Γ) (i : Idx Γ J) : (γ • i).j = i.j := rfl
end Idx
end UpperTheory.V.Cj.A
