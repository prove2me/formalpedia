-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.entry_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:49:09.375361+00:00
-- url     : https://prove2.me/submissions/41b9d3a2-509e-4c88-986b-e870785a0b64

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_49.hex_1a.Thm_Formalism_FourierDecayAlt_P_Dx1_ptSize_cons
import Theorems.hex_47.hex_ab.Thm_Formalism_FourierDecayAlt_P_Dx1_pp_lt
import Theorems.hex_53.hex_1f.Thm_Formalism_FourierDecayAlt_P_Dx1_pp_ge
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_01.hex_de.Thm_PI_QmSandwichWork_main
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_19.hex_3e.Thm_PI_QnWCellW_main
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val


section
section
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate Matrix
namespace Formalism.FourierDecayAlt.P.Dx1.SN
noncomputable section
end
end Formalism.FourierDecayAlt.P.Dx1.SN
open Finset
namespace Formalism.FourierDecayAlt.P.Dx1.LZ
noncomputable section
section alg
variable {X : Type} [AddCommGroup X] [Module ℂ X]
variable {S : Type} [Fintype S] [DecidableEq S]
variable (QQ : ℂ → Wd.M2 (Op X))
variable {QQ}
end alg
section alg2
variable {X : Type} [AddCommGroup X] [Module ℂ X] {S : Type} [Fintype S] [DecidableEq S]
  {QQ : ℂ → Wd.M2 (Op X)}
end alg2
section lev0
open Formalism.FourierDecayAlt.Q
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end lev0
section analysis
open Formalism.FourierDecayAlt.Q
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end analysis
section betaC
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end betaC
section tl
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end tl
section main
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end main
end
end Formalism.FourierDecayAlt.P.Dx1.LZ
end
section
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Finset NumberField
open scoped ComplexConjugate Matrix ComplexOrder
namespace Formalism.FourierDecayAlt.P.Dx1
noncomputable section
open Classical
private theorem hasDerivAt_exp_smul_apply_zero : ∀ (p : C.LPt) (i a : ℕ), a < ptSize p →
    ptEntry p i a = if i = ptPartner p a then ptScal p a else 0 := by
  intro p
  induction p with
  | nil =>
    intro i a ha
    simp [ptSize] at ha
  | cons b rest ih =>
    obtain ⟨s, t⟩ := b
    intro i a ha
    rw [ptSize_cons] at ha
    by_cases has : a < s
    · rw [pp_lt has]
      simp only [ptEntry, ptScal, if_pos has]
      by_cases his : i < s
      · rw [if_pos ⟨his, has⟩]
        by_cases he : i + a + 1 = s
        · rw [if_pos he, if_pos (by omega)]
        · rw [if_neg he, if_neg (by omega)]
      · rw [if_neg (fun h => his h.1), if_neg (fun h => by omega), if_neg (by omega)]
    · rw [pp_ge has]
      simp only [ptEntry, ptScal, if_neg has]
      by_cases his : i < s
      · rw [if_neg (fun h => has h.2), if_neg (fun h => by omega), if_neg (by omega)]
      · rw [if_neg (fun h => his h.1), if_pos ⟨by omega, by omega⟩, ih (i - s) (a - s) (by omega)]
        by_cases he : i - s = ptPartner rest (a - s)
        · rw [if_pos he, if_pos (by omega)]
        · rw [if_neg he, if_neg (by omega)]
section modwd
variable {X : Type} [AddCommGroup X] [Module ℂ X] {Y : Type} [AddCommGroup Y] [Module ℂ Y]
  {A : Type} [Ring A] [Algebra ℂ A]
  (K : Submodule ℂ X) (res : X →ₗ[ℂ] Y) (φ : A →ₐ[ℂ] Module.End ℂ Y)
variable {S : Type} [Fintype S] [DecidableEq S]
variable [StarRing A]
end modwd
section pos
end pos
end
end Formalism.FourierDecayAlt.P.Dx1
end
section
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants Finset
open scoped ComplexConjugate Matrix
namespace Formalism.FourierDecayAlt.P.Dx1.Rel
noncomputable section
open Classical
section geo
variable {k r : ℕ}
end geo
end
end Formalism.FourierDecayAlt.P.Dx1.Rel
end
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P
end

set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Finset NumberField
open scoped ComplexConjugate Matrix ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.Dx1
theorem _root_.solution : ∀ (p : C.LPt) (i a : ℕ), i < ptSize p → a < ptSize p →
    ptEntry p i a = if i = ptPartner p a then ptScal p a else 0 := by
  exact fun p i a _ ha => hasDerivAt_exp_smul_apply_zero p i a ha
end Formalism.FourierDecayAlt.P.Dx1
