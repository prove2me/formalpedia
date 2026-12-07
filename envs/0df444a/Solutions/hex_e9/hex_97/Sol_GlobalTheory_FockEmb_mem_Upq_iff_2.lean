-- Prove2me | solution 2 for GlobalTheory.FockEmb.mem_Upq_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:49:14.357042+00:00
-- url     : https://prove2.me/submissions/bcc0dc3f-faae-4fc3-af8a-d1d7e059cd30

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
theorem solution {p q : ℕ} (g : GL (Ix p q) ℂ) :
    g ∈ Formalism.UG.Upq p q ↔ (g : Mat p q)ᴴ * Formalism.UG.Jpq p q * (g : Mat p q) = Formalism.UG.Jpq p q := by 
  exact Iff.rfl
