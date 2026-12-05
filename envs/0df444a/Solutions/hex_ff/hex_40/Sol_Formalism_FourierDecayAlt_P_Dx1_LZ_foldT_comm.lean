-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.LZ.foldT_comm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:09:01.044664+00:00
-- url     : https://prove2.me/submissions/1967cde8-6984-446d-9086-3e9808e5735a

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_19.hex_92.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_good_CV
import Theorems.hex_75.hex_dc.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_good_Tc
import Theorems.hex_ce.hex_be.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_smooth_foldT
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_c5.hex_52.Thm_Formalism_FourierDecayAlt_P_Qx2_smooth_zero
import Theorems.hex_58.hex_67.Thm_Formalism_FourierDecayAlt_P_capelli_commutation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate Matrix
open Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.LZ
noncomputable section
open Formalism.FourierDecayAlt.Q
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem scalarIn {T : (Mx k r → E) → Mx k r → E} (hT : Qx2.Good k r 0 Set.univ T) {f : Mx k r → E}
    (hf : SmoothLev k r 0 Set.univ f) (c : ℂ) {x : Mx k r} (hx : x ∈ Glev k r 0 ∩ Set.univ) :
    T (fun y => c • f y) x = c • T f x := by
  have h := hT.lin (fun _ => 0) f c Qx2.smooth_zero hf x hx
  simp only [zero_add] at h
  rw [h, hT.map_zero hx, zero_add]

private theorem commuteTc (s Y Y' : ℂ) {f : Mx k r → E} (hf : SmoothLev k r 0 Set.univ f) {g : Mx k r}
    (hg : g ∈ Glev k r 0 ∩ Set.univ) : Tc k r s Y (Tc k r s Y' f) g = Tc k r s Y' (Tc k r s Y f) g := by
  have h1 : CV k r Y (Tc k r s Y' f) g = s • CV k r Y (CV k r Y' f) g :=
    scalarIn (good_CV Y) ((good_CV Y').sm f hf) s hg
  have h2 : CV k r Y' (Tc k r s Y f) g = s • CV k r Y' (CV k r Y f) g :=
    scalarIn (good_CV Y') ((good_CV Y).sm f hf) s hg
  have hc := Formalism.FourierDecayAlt.P.capelli_commutation E k r 0 Set.univ f isOpen_univ hf g hg (uC k r 0 Y) (uC k r 0 Y')
  show s • CV k r Y (Tc k r s Y' f) g = s • CV k r Y' (Tc k r s Y f) g
  rw [h1, h2]
  unfold CV
  rw [hc]

theorem solution (s : ℂ) (a : C.Letter) : ∀ (L : List C.Letter) {f : Mx k r → E},
    SmoothLev k r 0 Set.univ f → ∀ g ∈ Glev k r 0 ∩ Set.univ,
      foldT k r s L (Tc k r s (a.2 : ℂ) f) g = Tc k r s (a.2 : ℂ) (foldT k r s L f) g
  | [], _, _, _, _ => rfl
  | b :: L, f, hf, g, hg => by
    show Tc k r s (b.2 : ℂ) (foldT k r s L (Tc k r s (a.2 : ℂ) f)) g =
      Tc k r s (a.2 : ℂ) (Tc k r s (b.2 : ℂ) (foldT k r s L f)) g
    rw [(good_Tc s (b.2 : ℂ)).loc _ _ (solution s a L hf) g hg]
    exact commuteTc s _ _ (smooth_foldT s L hf) hg
