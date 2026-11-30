-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.TupTied.psi_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:11:28.703005+00:00
-- url     : https://prove2.me/submissions/2f99fe2b-674e-4b4a-b0b1-14d9c6d1e46b

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_6f.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsUnitaryOfOrder
import Definitions.hex_36.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TrueColumnChoicesHeckeCharReferenceEqOne
import Theorems.hex_46.hex_8e.Thm_GlobalTheory_Mem_Chr_isPsi_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr
open Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace GlobalTheory.Mem.Chr
namespace TupTied
theorem _root_.solution {D : D7} {C : CharFrame D} {nch : NChoice D} (Tp : TupTied D C nch) (w : D.what₂.places.Pl) :
    ∃ Q, IsPsi (D.what₂.places.resChar w) Q (Tp.psi w) := by
  by_cases h : D.what₂.muAt w = D.what₂.mu0
  · exact ⟨∅, by rw [Tp.psi_un w h]; exact isPsi_one _⟩
  · exact ⟨_, Tp.psi_is w h⟩
end TupTied
end GlobalTheory.Mem.Chr
