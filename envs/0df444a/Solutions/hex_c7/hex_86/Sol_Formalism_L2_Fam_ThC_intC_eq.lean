-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.intC_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:07:10.983891+00:00
-- url     : https://prove2.me/submissions/5fbea517-427e-4820-bda4-5e9cfafbebd1

import Definitions.hex_63.hex_39.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCB
import Definitions.hex_7a.hex_a1.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraTheta
import Definitions.hex_b2.hex_d1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_BaseFormAnisotropicOrthogonalSingle
import Definitions.hex_73.hex_c0.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCF
import Theorems.hex_73.hex_d6.Thm_Formalism_L2_Fam_ThC_pairC_spec
import Theorems.hex_2a.hex_25.Thm_Formalism_L2_Fam_ThC_fd_int_eq
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (hE : VolEx D) (hU : VolU D) {V : HSp D} (hV : V.SigOK) {μ : Measure (GA D V)} {𝓕 : Set (GA D V)}
    (h : IsVolPair D V μ 𝓕) (f : GA D V → ℂ) (hf : ∀ γ ∈ GQ V, ∀ x, f (γ * x) = f x) :
    intC V f = ∫ x in 𝓕, f x ∂μ := by
  have s := pairC_spec hE V
  have e : (pairC V).1 = μ := hU V hV _ _ (s.2.2 hV).1 h.1
  unfold intC
  have s2 := s.2.1
  rw [e] at s2 ⊢
  exact fd_int_eq h.1.1 s2 h.2 f hf
end Formalism.L2.Fam.ThC
