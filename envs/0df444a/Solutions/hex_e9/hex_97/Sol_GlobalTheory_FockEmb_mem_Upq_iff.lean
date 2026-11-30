-- Prove2me | solution 1 for GlobalTheory.FockEmb.mem_Upq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:02:38.422902+00:00
-- url     : https://prove2.me/submissions/d592e7b1-411d-4126-b781-a9bf8dc27570

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_fd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoverTensorHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta MeasureTheory
open scoped Matrix Kronecker
noncomputable section
open GlobalTheory
open GlobalTheory.FockEmb
namespace GlobalTheory.FockEmb
theorem _root_.solution {p q : ℕ} (g : GL (Ix p q) ℂ) :
    g ∈ Formalism.UG.Upq p q ↔ (g : Mat p q)ᴴ * Formalism.UG.Jpq p q * (g : Mat p q) = Formalism.UG.Jpq p q :=
  Iff.rfl
end GlobalTheory.FockEmb
