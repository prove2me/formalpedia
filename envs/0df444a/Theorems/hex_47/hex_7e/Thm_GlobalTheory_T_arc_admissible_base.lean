-- Prove2me | Theorems.hex_47.hex_7e.Thm_GlobalTheory_T_arc_admissible_base
-- name    : GlobalTheory.T.arc_admissible_base
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:23:20.869673+00:00
-- url     : https://prove2.me/theorems/477e4197-4a9d-5b03-8fe2-9e0ec8531850
-- title:
--   T: arc admissible base
-- statement:
--   The T construction uses the arc admissible base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ArcAdmissibleBaseStatement.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ArcAdmissibleBaseStatement.lean#L17-L24

import Mathlib
import Definitions.hex_55.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArcAdmissibleBase
import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_d8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntOfIsIntegral
import Definitions.hex_47.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPAdicArcBase
import Definitions.hex_6f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowerSeriesArcAbelianLocus
import Definitions.hex_9b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompactifiedModuliPartOne
import Definitions.hex_37.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelPointsEqOfSameDegenerationData
import Definitions.hex_a9.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AdmissibleBasePowerSeriesSpanX
import Definitions.hex_20.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArcAdmissibleBaseStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.arc_admissible_base : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l)
    (c : Coeff l) (Z : Model Xo c (algebraMap (𝓞 c.F) c.F)) (O' : Type) [CommRing O'] [IsDomain O'] [CharZero O']
    (b : 𝓞 c.F →+* O') (a : ArcIn D l (algebraMap (𝓞 c.F) c.F) O' b) (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
    [CharZero R] (I : Ideal R) (f : O' →+* R) (u : R), AdmBase R I → I ≠ ⊤ → Function.Injective f →
    ∀ χ χ' : Sp R ⟶ Z.X, Set.range (Out.jK R ≫ χ) ⊆ Set.range Z.j → Set.range (Out.jK R ≫ χ') ⊆ Set.range Z.j →
      χ ≫ Z.s = spMap f ≫ spMap b → χ' ≫ Z.s = spMap f ≫ spMap b → Z.HasArcData a I f u χ → Z.HasArcData a I f u χ' →
      χ = χ' := by sorry
