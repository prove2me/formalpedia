-- Prove2me | solution 1 for GlobalTheory.ShFam.GalCarry.exists_auxiliary_data_metric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:09:15.014758+00:00
-- url     : https://prove2.me/submissions/a84ae45a-d010-4cf0-9e9f-cfbc51c5100c

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_5e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAuxiliaryMetricPullback
import Theorems.hex_3d.hex_58.Thm_GlobalTheory_ShFam_GalCarry_Tw_metric_at_auxiliary_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
set_option autoImplicit false
noncomputable section
open Limits MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.PullbackSections GlobalTheory.LieMet
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ShFam.GalCarry
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) [SmoothOfRelativeDimension Dw.dim (genStr Z)] (T : Tw Z) (x : OddPrimesWithRootsOfUnity Z), ∃ x₂ : OddPrimesWithRootsOfUnity Z, ∀ σ y, T.MetAt y (x.eigMet σ) (x₂.eigMet σ) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ T x => ⟨T.auxiliary_data_pullback x, fun _ y => T.metric_at_auxiliary_pullback x y⟩
end GlobalTheory.ShFam.GalCarry
