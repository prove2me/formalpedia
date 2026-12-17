-- Prove2me | solution 1 for GlobalTheory.T.exists_auxiliary_metric_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:56:25.452487+00:00
-- url     : https://prove2.me/submissions/311dcc01-7c6d-4ae9-980a-7fca941a081d

import Mathlib
import Definitions.hex_5e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAuxiliaryMetricPullback
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_45.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAuxiliaryMetricPullbackStatement
import Theorems.hex_d7.hex_fb.Thm_GlobalTheory_ShFam_GalCarry_exists_auxiliary_data_metric


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) [SmoothOfRelativeDimension Dw.dim (genStr Z)] (T : Tw Z) (x : OddPrimesWithRootsOfUnity Z), ∃ x₂ : OddPrimesWithRootsOfUnity Z, ∀ σ y, T.MetAt y (x.eigMet σ) (x₂.eigMet σ) := by
  first | exact @GlobalTheory.ShFam.GalCarry.exists_auxiliary_data_metric | exact GlobalTheory.ShFam.GalCarry.exists_auxiliary_data_metric | (intros; apply GlobalTheory.ShFam.GalCarry.exists_auxiliary_data_metric <;> assumption)
end _root_.GlobalTheory.T
