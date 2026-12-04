-- Prove2me | solution 1 for Formalism.L2.G.gatE_of_gatIs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:19:16.911476+00:00
-- url     : https://prove2.me/submissions/c1dd7005-df8b-4ca2-9cb7-108ff11e0d39

import Definitions.hex_8d.hex_e2.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_StdSub
import Definitions.hex_fc.hex_f2.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ExtWRec
import Definitions.hex_20.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NpDescFOfValRatF
import Definitions.hex_f1.hex_3c.Def_Formalism_LocalToGlobal_HermitianColumns_ColsHerm
import Definitions.hex_d8.hex_bc.Def_Formalism_LocalToGlobal_HermitianColumns_BaseModelLevelEq
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_dd.hex_01.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsGat
import Definitions.hex_3a.hex_fc.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsRec
import Definitions.hex_ea.hex_09.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_GramDetIsUnit
import Definitions.hex_43.hex_99.Def_Formalism_LocalToGlobal_GroupLattices_StdSubAtOfRing
import Theorems.hex_24.hex_30.Thm_Formalism_L2_G_Cmp_finClasses
import Theorems.hex_46.hex_b9.Thm_Formalism_L2_G_Cmp_trivStab
import Theorems.hex_a0.hex_6c.Thm_Formalism_L2_G_isUnit_det_gram0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G NumberField Formalism.L2.Forms
open Formalism Formalism.L2 Formalism.L2.G
variable {Os Ks O Kf O' Kf' : Type} [CommRing Os] [Field Ks] [Algebra Os Ks] [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf] [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Field Kf']
  [Algebra O' Kf']
attribute [local instance] Formalism.BasicNotions.factResChar Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.G
theorem _root_.solution (D : D7) (H : LevelData D) (hT : ∀ u, Cmp.TrivStabU (H u))
    (h : ∀ u w hg, GatIs D H u w hg) : TrivialStabiliserFiniteClasses D := by
  intro u w hg
  obtain ⟨W, Qq, O, Kf, _, _, _, _, _, _, _, _, _, _, n', ι, σ, j, w0, hS, nV, r, m, lam0, dom, hk, I, ψ, e, hH, heq⟩ :=
    h u w hg
  rw [heq]
  exact ⟨Cmp.trivStab hS r lam0 dom hk I ψ e (isUnit_det_gram0 D.sp) hH (hT u),
    Cmp.finClasses hS r lam0 dom hk I ψ e (isUnit_det_gram0 D.sp) hH⟩
end Formalism.L2.G
