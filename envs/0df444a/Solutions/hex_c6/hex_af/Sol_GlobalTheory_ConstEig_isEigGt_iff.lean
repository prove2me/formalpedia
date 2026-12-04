-- Prove2me | solution 1 for GlobalTheory.ConstEig.isEigGt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:17:51.221283+00:00
-- url     : https://prove2.me/submissions/27619e2a-6242-45d9-97df-e8f48d3a3a65

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ArcFramePointTruncation
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArc
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Definitions.hex_69.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessTangentPoint
import Theorems.hex_f8.hex_57.Thm_GlobalTheory_ConstEig_lieImg_scale
import Theorems.hex_63.hex_c7.Thm_GlobalTheory_ConstEig_lieImg_act
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_93.hex_4d.Thm_GlobalTheory_ConstLie_eq_of_red
import Theorems.hex_63.hex_1c.Thm_GlobalTheory_ConstLie_exists_isPull
import Theorems.hex_ab.hex_bc.Thm_GlobalTheory_ConstLie_main
import Theorems.hex_85.hex_1b.Thm_GlobalTheory_ConstTanFormal_main
import Theorems.hex_ec.hex_19.Thm_GlobalTheory_ConstTanRed_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_e1.hex_54.Thm_GlobalTheory_FormalPoint_HasCoords_unique
import Theorems.hex_48.hex_af.Thm_GlobalTheory_FormalPoint_IsPointOf_unique
import Theorems.hex_34.hex_7e.Thm_GlobalTheory_FormalValue_IsTau_unique
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_0a.hex_09.Thm_GlobalTheory_NilpotentLift_main
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstEig
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ArcQ
namespace GlobalTheory.ConstEig
theorem _root_.solution : Out.GlobalFnsSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] (b : O →+* A) (a : ArcIn Dw l β A b) (χ : Sp (PowerSeries A) ⟶ Y.X) (W : Wit Y a χ) (t : 𝓞 E →+* A) (ν : Out.GtPt a.D₀ (epsR A)) (v : epsR (PowerSeries A) ⟶ W.t.G), LieImg W ν v → ((letI := H.starRing; GlobalTheory.IndefiniteRowSideFullHecke.SectionsThroughEpsilonPoints.IsEigGt a.oa t ν) ↔ ∀ x : 𝓞 E, (v ≫ W.t.act.act x).left = spMap (epsScaleR (PowerSeries.C (R := A) (t x))) ≫ v.left) := by
  intro hG E _ _ _ H Dw l Xo c O _ β Y A _ _ _ _ b a χ W t ν v hv
  letI := H.starRing
  refine forall_congr' fun x => ⟨fun ⟨ν', h₁, h₂⟩ => ?_, fun h => ?_⟩
  · have e := (ConstLie.main hG E H Dw l Xo c O β Y A b a χ W ν').1.unique (lieImg_act W hG hv x h₂)
      (lieImg_scale W hG hv (t x) h₁)
    exact congrArg (fun q => q.left) e
  · obtain ⟨ν', h₂⟩ := TorusModel.exists_isSmulPt hG a.oa x ν
    obtain ⟨ν'', h₁⟩ := ConstLie.exists_isPull (scaleE (t x)) ν
    obtain rfl : ν' = ν'' := ConstLie.eq_of_red W hG (lieImg_act W hG hv x h₂) (lieImg_scale W hG hv (t x) h₁)
      (congrArg (ConstLie.redE A ≫ ·) h)
    exact ⟨ν', h₁, h₂⟩
end GlobalTheory.ConstEig
