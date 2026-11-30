-- Prove2me | solution 1 for GlobalTheory.PointEquivariance.rkK_ratIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:02:27.894314+00:00
-- url     : https://prove2.me/submissions/cb33e597-9d96-41d3-aac1-8845a53101b7

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Theorems.hex_58.hex_7f.Thm_GlobalTheory_PointEquivariance_ratIso_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.PointEquivariance
variable (I : AutInst) (x a : I.GA) (γ : GL (Fin I.n) I.E)
namespace GlobalTheory.PointEquivariance
theorem _root_.solution (N : Submodule (𝓞 I.E) (Fin I.n → I.E)) : rkK (ratIso I γ N) = rkK N := by
  unfold Formalism.HN.rkK
  rw [ratIso_apply, Submodule.map_coe, LinearMap.coe_restrictScalars]
  have e : Matrix.toLin' (γ : Matrix (Fin I.n) (Fin I.n) I.E) =
      ((ratEquiv I γ : (Fin I.n → I.E) ≃ₗ[I.E] (Fin I.n → I.E)) : (Fin I.n → I.E) →ₗ[I.E] (Fin I.n → I.E)) := rfl
  rw [e, Submodule.span_image, LinearEquiv.finrank_map_eq]
end GlobalTheory.PointEquivariance
