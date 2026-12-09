-- Prove2me | solution 1 for GlobalTheory.ShFam.CarriesAt.par_of_tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T17:38:14.666187+00:00
-- url     : https://prove2.me/submissions/00461ad1-67cb-4bab-93ee-b2c2d574245e

import Mathlib
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TriIff
import Definitions.hex_a8.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LieEigenspaceFrameStableOfIsLocalRing
import Definitions.hex_a2.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LieEigenspaceFrameCoordinatesComp
import Definitions.hex_01.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LieEigenspaceFrameCoordinatesUniqueInvertible
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_4f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarriesFlagsIffAdaptedFrameAtImage
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.FlagBundle
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.CarriesAt
variable {ι : Type} {m : ι → ℕ} {K : Type} [Field K]
namespace GlobalTheory.ShFam.CarriesAt
theorem _root_.solution {h : Mat m K} (hd : ∀ τ i, h τ i i ≠ 0) (hl : ∀ τ i k, i < k → h τ i k = 0) : Par m ⊤ h := fun τ => by
  have hdet : (h τ).det ≠ 0 := by
    rw [Matrix.det_of_lowerTriangular (h τ) fun i j hij => hl τ i j hij]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hd τ i
  exact ⟨fun _ _ => trivial, hdet, trivial, fun i j _ hij => hl τ i j hij⟩
end GlobalTheory.ShFam.CarriesAt
