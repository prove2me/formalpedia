-- Prove2me | solution 1 for Formalism.L2.Pj.derivAt_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:15:48.134337+00:00
-- url     : https://prove2.me/submissions/3a613834-f847-42e4-bb53-7ee3a24154d5

import Definitions.hex_df.hex_37.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifLeaves
import Definitions.hex_41.hex_25.Def_Formalism_LocalToGlobal_ProjectiveLattices_FibreUniformisationLevelTwo
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
variable {g : ℕ} {e : Fin g ≃ Σ τ : E →+* ℂ, Fin (Dw.mult τ)}
  {F : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) (fun j => relab c σ (e j).1)}
namespace Formalism.L2.Pj
theorem _root_.solution (hTE : ExpTan e F) {i : Fin F.n} {P : (F.Di i).La →+ (Fin g → ℂ)}
    (hP : IsPeriod (F.Di i) (fun j => relab c σ (e j).1) P) {w w' : Fin g → ℂ}
    {v : Sp (DualNumber (CAt σ)) ⟶ Xo.univ.t.G.left} (h1 : IsDerivAt0 (fun z => (F.ex i P z).left) w v)
    (h2 : IsDerivAt0 (fun z => (F.ex i P z).left) w' v) : w = w' := by
  have ht := (hTE i P hP w v h1).1
  let v0 : ReciprocityTheory.ChartRestriction.G.Geo.Tor.epsPt (F.u i P) ⟶ Xo.univ.t.G := Over.homMk v ht.1
  exact ((F.ex_diff i P hP).2 v0 h1.1).unique h1 h2
end Formalism.L2.Pj
