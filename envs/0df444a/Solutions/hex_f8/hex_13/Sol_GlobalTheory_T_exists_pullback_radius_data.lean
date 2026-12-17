-- Prove2me | solution 1 for GlobalTheory.T.exists_pullback_radius_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:37:15.005305+00:00
-- url     : https://prove2.me/submissions/6401c2c8-7192-4f82-b57c-f75312247616

import Mathlib
import Definitions.hex_c7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullbackRadiusData
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_5d.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullbackRadiusDataStatement
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_c4.hex_72.Thm_GlobalTheory_ShFam_AutPull_exists_auxiliary_data_pullback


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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) [SmoothOfRelativeDimension Dw.dim (genStr Z)] (T : Tw Z) (x : OddPrimesWithRootsOfUnity Z), ∃ x₁ : OddPrimesWithRootsOfUnity Z, ∀ σ y, x₁.r σ y = x.r σ (T.pt y) := by
  first | exact @GlobalTheory.ShFam.AutPull.exists_auxiliary_data_pullback | exact GlobalTheory.ShFam.AutPull.exists_auxiliary_data_pullback | (intros; apply GlobalTheory.ShFam.AutPull.exists_auxiliary_data_pullback <;> assumption)
end _root_.GlobalTheory.T
