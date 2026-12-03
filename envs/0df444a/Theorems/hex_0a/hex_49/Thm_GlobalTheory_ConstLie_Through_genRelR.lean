-- Prove2me | Theorems.hex_0a.hex_49.Thm_GlobalTheory_ConstLie_Through_genRelR
-- name    : GlobalTheory.ConstLie.Through.genRelR
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:07:44.156647+00:00
-- url     : https://prove2.me/theorems/0a49b9b8-74c4-51f4-9286-95fc9a5614ae
-- title:
--   Through: gen Rel R
-- statement:
--   The Through construction uses the gen Rel R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsUniqueConstantTangentVectorsAlongArc.lean#L158-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsUniqueConstantTangentVectorsAlongArc.lean#L158-L168

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Definitions.hex_2a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantTangentEqFormalPointTransported
import Definitions.hex_ca.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantTangentReductionEqOrigin
import Definitions.hex_cc.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueTorusExtensionPointOfGroupPoint
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArc
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory GlobalTheory.ConstLie
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open GlobalTheory.ConstTan GlobalTheory.FormalPoint
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {D : DegPre R}
  {D' : DegPre R'} {Φ : D'.P.A.left ⟶ D.P.A.left} (w : LB.Iso D'.P.L (D.P.L.pull Φ)) (e : D.X → D'.X)
  {T : Over (Sp R)} {T' : Over (Sp R')} (h : T'.left ⟶ T.left)
variable {w e h}

theorem GlobalTheory.ConstLie.Through.genRelR {A : Type} [CommRing A] [IsLocalRing A] (hw : w.IsGen) {g₀ : GtPt D T} {g : GtPt D' T'}
    (H : Through w e h g₀ g) (r : Sp A ⟶ T'.left) (x : D.X) {pt : Fin 4 → (Sp A ⟶ D'.P.A.left)}
    {t : LB.Gen (LB.LinComb D'.P.L pt DegPre.gtε)} (ht : t.IsGen)
    (hp : ∀ k, pt k = r ≫ DegPre.gtφT D' T' g.b (e x) k)
    (hv : ∀ J, Good D'.P.L (cpt A) J → val t (𝟙 _) (cpt A) J = val (g.s (e x)) r (cpt A) J) :
    GenRelR w t (LB.pullGen _ _ _ (g₀.s x) (r ≫ h)) := by sorry
