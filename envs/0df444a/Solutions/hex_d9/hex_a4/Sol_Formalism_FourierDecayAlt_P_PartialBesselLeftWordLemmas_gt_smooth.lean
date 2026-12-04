-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas.gt_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:17:05.808493+00:00
-- url     : https://prove2.me/submissions/aac26e8d-e0ee-46d0-8ea3-ca79059ec295

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_e8.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PartialBesselSmoothCompactSupport
import Theorems.hex_31.hex_53.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_ck_at
import Theorems.hex_84.hex_a2.Thm_Formalism_FourierDecayAlt_P5_Rad_smoothLev_of_ck
import Theorems.hex_79.hex_47.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.B4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas
theorem _root_.solution (Bj : B.RealPlaceData k ρ Wp Wq) (B0 : B.RealPlaceData k n Wp Wq) (e : p + ρ = n)
    {H : Mat k n → (Wq →L[ℂ] Wp)} {Cs : Set (Mat k n)} (hH : CkOn ⊤ (GV k n) H) (hCs : IsCompact Cs)
    (hHC : ∀ g ∈ GV k n, g ∉ Cs → H g = 0) {Ω : Set (Mat k n)} (hΩ : IsOpen Ω)
    (hP : PartialBesselProperness.Proper Bj B0 e Cs Ω) :
    Q.SmoothLev k n 0 (iotL k n ⁻¹' Ω) (Gt Bj e (fun y => PBG.Kr B0 H (iotL k n y))) :=
  Formalism.FourierDecayAlt.P5.Rad.smoothLev_of_ck (hΩ.preimage (iotL k n).continuous) fun m g₀ hg₀ => by
    obtain ⟨U', F', hU', hgU', hF', he⟩ := ck_at Bj B0 e hH hCs hHC hP m hg₀.1.1 hg₀.2
    exact ⟨U', F', hU', hgU', hF', fun g hg hgl => he g hg hgl.1⟩
end Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas
