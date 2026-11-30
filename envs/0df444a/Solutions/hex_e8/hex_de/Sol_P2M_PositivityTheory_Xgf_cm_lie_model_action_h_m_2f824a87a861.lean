-- Prove2me | solution 1 for P2M_PositivityTheory_Xgf_cm_lie_model_action_h_m_2f824a87a861
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:51:30.03655+00:00
-- url     : https://prove2.me/submissions/68bb4e15-471f-43be-8732-7c520c0f0568

import Definitions.hex_99.hex_09.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_Models
import Definitions.hex_d0.hex_5c.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_IntegralLieModel
import Theorems.hex_ac.hex_a6.Thm_PositivityTheory_Xgf_cm_lie_model_action_models
import Theorems.hex_a5.hex_62.Thm_PositivityTheory_Xgf_isogeny_decomposition_product


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.cm_lie_model_action
open PositivityTheory.Xgf.isogeny_decomposition_product
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty} {i : Fin FU.n}
  {Z : ∀ b : Bool, Curve0 H (sgnRt H b)} {P : (FU.Di i).La →+ (Fin g → ℂ)} {hP : IsPeriod (FU.Di i) ty P}
  (X : CMPack Z c FU i hP)
namespace PositivityTheory.Xgf.cm_lie_model_action
theorem _root_.solution : (Mm X).IsActOf Xo.univ.t.act.act (ρm X) := (models X).choose_spec.choose_spec.1
end PositivityTheory.Xgf.cm_lie_model_action
