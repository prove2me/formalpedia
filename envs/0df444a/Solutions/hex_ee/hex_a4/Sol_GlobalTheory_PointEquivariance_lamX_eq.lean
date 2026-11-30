-- Prove2me | solution 1 for GlobalTheory.PointEquivariance.lamX_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:26:53.67807+00:00
-- url     : https://prove2.me/submissions/626ca888-86a2-404c-96b4-9c94fa3353b3

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance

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
variable (I : AutInst) (x x' : I.GA)
  (Φ : Submodule (𝓞 I.E) (Fin I.n → I.E) ≃o Submodule (𝓞 I.E) (Fin I.n → I.E))
namespace GlobalTheory.PointEquivariance
theorem _root_.solution : lamX I x = Formalism.UG.CS.globLat (F := I.F) (x.2 : GL (Fin I.n) _) I.L := by
  have hL : I.Lf = Formalism.UG.latS (F := I.F) (Af I.F) (IntAf I.F I.E) I.L := by
    rw [AutInst.Lf, lamAf, Formalism.UG.latS, Set.image_eq_range]
    rfl
  have hset : {y : Fin I.n → I.E | I.fmat x.2⁻¹ *ᵥ (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (y i)) ∈ I.Lf} =
      (Formalism.UG.CS.globLat (F := I.F) (x.2 : GL (Fin I.n) _) I.L : Set (Fin I.n → I.E)) := by
    ext y
    rw [hL]
    rfl
  rw [lamX, hset, Submodule.span_eq]
end GlobalTheory.PointEquivariance
