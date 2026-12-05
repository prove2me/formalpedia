-- Prove2me | solution 1 for GlobalTheory.EulerTw.continuous_prjG
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:39:48.735932+00:00
-- url     : https://prove2.me/submissions/13c47af8-5d3f-4083-988e-bfc08a554bc1

import Mathlib
import Definitions.hex_a3.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwOrbEqFinsum
import Definitions.hex_47.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSrcMemOrb
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_25.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThUContinuousInvol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.EulerTw
theorem solution (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (T : Finset (Pl E)) :
    Continuous (prjG E n T) := by
  have hc : Continuous (prjM E n T) := by
    show Continuous fun M : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 E) E) =>
      idem E T • M + (1 - idem E T) • (1 : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 E) E))
    exact (continuous_id.const_smul (idem E T)).add
      (continuous_const (y := (1 - idem E T) • (1 : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 E) E))))
  exact Continuous.units_map (prjM E n T) hc
