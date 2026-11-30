-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.GammaStableInverse.invSub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:21:18.990467+00:00
-- url     : https://prove2.me/submissions/d37eb2f4-df9d-43f7-945f-f92c63327c47

import Mathlib
import Definitions.hex_b8.hex_6b.Def_Formalism_CoboundaryTransfers_Statement
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_02.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GammaStableInverse

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GammaStableInverse
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {A D : Type} [CommRing A] [AddCommGroup D] [Module A D]
namespace GlobalTheory.IndefiniteRowSideFullHecke.GammaStableInverse
theorem _root_.solution {a : A} {M M' : Submodule A D} (h : M ≤ invSub a M') :
    invSub a M ≤ invSub a M' := by
  rintro x ⟨k, hk⟩
  obtain ⟨j, hj⟩ := h hk
  exact ⟨j + k, by rwa [pow_add, mul_smul]⟩
end GlobalTheory.IndefiniteRowSideFullHecke.GammaStableInverse
