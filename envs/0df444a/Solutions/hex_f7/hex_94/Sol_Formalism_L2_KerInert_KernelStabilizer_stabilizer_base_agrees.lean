-- Prove2me | solution 1 for Formalism.L2.KerInert.KernelStabilizer.stabilizer_base_agrees
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:12:57.703947+00:00
-- url     : https://prove2.me/submissions/693db779-ab80-4808-bb19-86ead9755cb7

import Definitions.hex_e7.hex_34.Def_Formalism_LocalToGlobal_InertKernelTheory_SecondKernelEntrywiseLastLevel
import Definitions.hex_3a.hex_42.Def_Formalism_LocalToGlobal_GroupLattices_ClassLocalOfEq
import Definitions.hex_db.hex_e3.Def_Formalism_LocalToGlobal_GroupLattices_StabilizerCount_StabiliserTrivialOfTiedChain
import Definitions.hex_50.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace
import Definitions.hex_1b.hex_d6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_KernelStabilizer
import Theorems.hex_51.hex_a3.Thm_Formalism_L2_G_StabilizerCardinality_card_stab0_of_equiv
import Theorems.hex_a1.hex_3d.Thm_Formalism_L2_G_TwTie0_clsAt0_of_gatIs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.KernelStabilizer
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.KerInert.SecondKernelInstances
namespace Formalism.L2.KerInert.KernelStabilizer
theorem _root_.solution : StabilizerEqualityAtZero := by
  intro D Gt cc Gd inQ T u μ w h _ Fl Lv Ch std vp unif eO eO_spec dG dG_spec om Y cls La hLa
  obtain ⟨c0⟩ := Formalism.L2.G.TwTie0.clsAt0_of_gatIs D Gd.herm.lev0 u w h (Gd.gat u w h) μ (T.eCls0 u μ) Lv
  rw [Formalism.L2.G.StabilizerCardinality.card_stab0_of_equiv D Gd.herm.lev0 u μ (T.eCls0 u μ) (fun c => ⟨T.eStab0 u μ c⟩) _]
  exact (c0.stab_zero La.1 La.2 (Y.Rep_lat 0 La hLa)).symm
end Formalism.L2.KerInert.KernelStabilizer
