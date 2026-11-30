-- Prove2me | Theorems.hex_03.hex_e5.Thm_Formalism_L2_Pj_derivAt_of_comb
-- name    : Formalism.L2.Pj.derivAt_of_comb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:37:44.849596+00:00
-- url     : https://prove2.me/theorems/03e5dde8-3397-5b2f-9e7b-5ae10ebe1f29
-- title:
--   Pj: deriv At of comb
-- statement:
--   The Pj construction uses the deriv At of comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FibreUniformisationLevelTwo.lean#L263-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FibreUniformisationLevelTwo.lean#L263-L281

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

theorem Formalism.L2.Pj.derivAt_of_comb (hL : ExpLin e F) {i : Fin F.n} {P : (F.Di i).La →+ (Fin g → ℂ)}
    (hP : IsPeriod (F.Di i) (fun j => relab c σ (e j).1) P) {m : ℕ} {w : Fin m → (Fin g → ℂ)}
    {vs : Fin m → (Sp (DualNumber (CAt σ)) ⟶ Xo.univ.t.G.left)} {cf : Fin m → ℂ}
    {v : Sp (DualNumber (CAt σ)) ⟶ Xo.univ.t.G.left}
    (hvs : ∀ j, IsDerivAt0 (fun z => (F.ex i P z).left) (w j) (vs j)) (hc : IsCombAt (F.u i P) vs cf v) :
    IsDerivAt0 (fun z => (F.ex i P z).left) (∑ j, cf j • w j) v := by sorry
