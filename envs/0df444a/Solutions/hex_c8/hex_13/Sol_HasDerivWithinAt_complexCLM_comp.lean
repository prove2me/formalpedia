-- Prove2me | solution 1 for HasDerivWithinAt.complexCLM_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:12:28.533278+00:00
-- url     : https://prove2.me/submissions/1a7ebb53-e064-4c89-b4a3-3707364d07a9

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
namespace HasDerivWithinAt
theorem _root_.solution {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {V : ℝ → F} {V' : F} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt V V' s t) (Φ : F →L[ℂ] G) :
    HasDerivWithinAt (fun x => Φ (V x)) (Φ V') s t :=
  (Φ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t h
end HasDerivWithinAt
