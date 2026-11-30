-- Prove2me | solution 1 for GlobalTheory.AffineIdealGlue.mem_glueIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:18:40.491285+00:00
-- url     : https://prove2.me/submissions/4fe92142-6c3e-4852-93aa-2d30963071ed

import Mathlib
import Definitions.hex_8c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSheafDataOfCompatible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GlobalTheory GlobalTheory.AffineIdealGlue
variable {X : Scheme.{0}}
namespace GlobalTheory.AffineIdealGlue
theorem _root_.solution {𝒜 : Set X.affineOpens} {k : ∀ W : X.affineOpens, Ideal Γ(X, W)}
    {V : X.affineOpens} {s : Γ(X, V)} :
    s ∈ glueIdeal 𝒜 k V ↔
      ∀ W ∈ 𝒜, ∀ h : W ≤ V, (X.presheaf.map (homOfLE h).op).hom s ∈ k W := by
  simp [glueIdeal, Submodule.mem_iInf]
end GlobalTheory.AffineIdealGlue
