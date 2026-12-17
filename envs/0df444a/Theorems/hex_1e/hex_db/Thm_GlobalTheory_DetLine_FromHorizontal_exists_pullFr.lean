-- Prove2me | Theorems.hex_1e.hex_db.Thm_GlobalTheory_DetLine_FromHorizontal_exists_pullFr
-- name    : GlobalTheory.DetLine.FromHorizontal.exists_pullFr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:56:59.347794+00:00
-- url     : https://prove2.me/theorems/1edbe8ab-6359-5d5c-a717-60ce1c475311
-- title:
--   From Horizontal: exists pull Fr
-- statement:
--   The From Horizontal construction uses the exists pull Fr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonvanishingDetLineSectionOfHorizontal.lean#L52-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonvanishingDetLineSectionOfHorizontal.lean#L52-L68

import Mathlib
import Definitions.hex_ef.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSectionOfChg
import Definitions.hex_84.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineHolFrames
import Definitions.hex_5f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigFrameMatch
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPtCompClosedPoint
import Definitions.hex_59.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalGenericFibreAffineFrameCover
import Definitions.hex_72.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H0NeBotOfHorizontalFunction
import Definitions.hex_1a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalEquationComplexPoints
import Definitions.hex_e9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatSectionIsFlat
import Definitions.hex_b0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonvanishingDetLineSectionOfHorizontal
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HermitianCompactForm GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.DetLine
open Formalism.L2.Pj GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.DetLine.FromGeneric GlobalTheory.ShFam.Hor.Sec
open GlobalTheory GlobalTheory.DetLine GlobalTheory.DetLine.FromHorizontal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Y : Model Xo c β} {V : Set (gen Y)} {τ : E →+* ℂ} {e : c.F →+* ℂ}

theorem GlobalTheory.DetLine.FromHorizontal.exists_pullFr {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') (b : Fr Y V τ R)
    {x' : Sp R' ⟶ gen Y} (hx : x' = spMap g ≫ b.1) :
    ∃ v w hf, factor g b (⟨x', v, w, hf⟩ : Fr Y V τ R') = 1 ∧
      ∀ u u', Agree b u → (∀ ρ i, u' ρ i = spMap (Chart.dualMapR g) ≫ u ρ i) →
        Agree (⟨x', v, w, hf⟩ : Fr Y V τ R') u' := by sorry
