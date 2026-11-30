-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.jdc_ckOn_ap
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:16:56.691978+00:00
-- url     : https://prove2.me/submissions/7fee3803-8f31-421e-b9dd-43e03221c946

import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_9a.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJD
import Definitions.hex_70.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDJDJComm
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_52.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalMeasurabilityWeakThreshold
import Definitions.hex_40.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveOrbitOpen
import Definitions.hex_a1.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadJFExists
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Matrix MeasureTheory
open Formalism Formalism.FourierDecayAlt
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open NumberField
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
theorem _root_.solution {UU : Set (B.Mat k r)} {a : B.Mat k r → (E₁ →L[ℂ] E₂)} {Φ : B.Mat k r → E₁}
    (ha : B.CkOn ⊤ UU a) (hΦ : B.CkOn ⊤ UU Φ) : B.CkOn ⊤ UU (fun g => a g (Φ g))  := by
  intro g₀ hg
  obtain ⟨U1, a', o1, m1, c1, e1⟩ := ha g₀ hg
  obtain ⟨U2, Φ', o2, m2, c2, e2⟩ := hΦ g₀ hg
  refine ⟨U1 ∩ U2, fun g => a' g (Φ' g), o1.inter o2, ⟨m1, m2⟩, ?_, fun g hg' hV => ?_⟩
  · have k1 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a' (U1 ∩ U2) := c1.mono (fun x hx => And.left hx)
    have k2 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ' (U1 ∩ U2) := c2.mono (fun x hx => And.right hx)
    have h1 := (ContinuousLinearMap.restrictScalarsL ℂ E₁ E₂ ℝ ℝ).contDiff.comp_contDiffOn k1
    exact h1.clm_apply k2
  · show a g (Φ g) = a' g (Φ' g)
    rw [e1 g hg'.1 hV, e2 g hg'.2 hV]

