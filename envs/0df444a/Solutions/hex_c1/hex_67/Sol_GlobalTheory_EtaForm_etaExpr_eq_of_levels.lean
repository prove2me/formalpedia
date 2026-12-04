-- Prove2me | solution 1 for GlobalTheory.EtaForm.etaExpr_eq_of_levels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:05:33.916735+00:00
-- url     : https://prove2.me/submissions/dc32cd9c-4f9b-469d-a06f-1a4005ea793f

import Mathlib
import Definitions.hex_62.hex_29.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_IsNullVal
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_d8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FaithfullyFlatPointsBaseChangeDescent
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_c3.hex_46.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHomStatement
import Definitions.hex_b4.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaNullValueExistsUniqueNaturalLinearStatement
import Definitions.hex_51.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FullLinearLevelCoverBaseChangeTorsorStatement
import Definitions.hex_c3.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EtaValAtExistsUniqueNatural
import Theorems.hex_99.hex_d9.Thm_GlobalTheory_EtaForm_map_etaExpr
import Theorems.hex_f0.hex_8d.Thm_GlobalTheory_EtaForm_etaExpr_comp
import Theorems.hex_b6.hex_8b.Thm_GlobalTheory_EtaForm_exists_level_baseChange
import Theorems.hex_d4.hex_b2.Thm_GlobalTheory_EtaForm_existsUnique_nullVal
import Theorems.hex_c8.hex_14.Thm_GlobalTheory_EtaForm_Model_etaExpr_comp
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_75.hex_73.Thm_GlobalTheory_FramedBaseChange_unique
import Theorems.hex_37.hex_6f.Thm_GlobalTheory_SegreCoord_Loc_unique
import Theorems.hex_18.hex_85.Thm_GlobalTheory_T_exists_framedPoint_baseChange_algHom
import Theorems.hex_74.hex_2b.Thm_GlobalTheory_T_fullLinearLevel_cover_baseChange_torsor
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.EtaForm
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EtaForm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.EtaForm
theorem _root_.solution (hL : Laws) {R : ℕ} (hR : Odd R) {J : Type} [Fintype J] {n : ℕ} (cf : J → ℤ)
    (x : J → Fin n → LatMod Dw (R ^ 4)) {T : Type} [CommRing T] [Algebra c.F T] {z : FrPt Xo c T}
    {ev ev' : LatMod Dw (R ^ 4) → (ptO Xo z.x ⟶ Xo.univ.t.G)} {w w' : LatMod Dw (R ^ 4) → T}
    (hev : IsFullLev Xo (R ^ 4) z.x ev) (hw : ∀ q, IsNullVal Xo c (R ^ 2) z (ev q) (w q))
    (hev' : IsFullLev Xo (R ^ 4) z.x ev') (hw' : ∀ q, IsNullVal Xo c (R ^ 2) z (ev' q) (w' q)) :
    etaExpr (R ^ 4) cf x w = etaExpr (R ^ 4) cf x w' := by
  have hk : 0 < R ^ 4 := pow_pos hR.pos _
  refine Module.eq_of_localization_maximal (R := T) (fun P _ => Localization.AtPrime P)
    (fun P _ => Algebra.linearMap T (Localization.AtPrime P)) _ _ fun P _ => ?_
  let ψ : T →ₐ[c.F] Localization.AtPrime P := IsScalarTower.toAlgHom c.F T _
  obtain ⟨u, hu⟩ := GlobalTheory.T.exists_framedPoint_baseChange_algHom hL E H Dw l Xo c T _ ψ z
  obtain ⟨e, he, hv⟩ := exists_level_baseChange hL hR ψ hu hev hw
  obtain ⟨e', he', hv'⟩ := exists_level_baseChange hL hR ψ hu hev' hw'
  obtain ⟨g, hg⟩ := ((GlobalTheory.T.fullLinearLevel_cover_baseChange_torsor hL E H Dw l Xo _ hk).2.2.1 _ u.x e he).2 e' he'
  have hww : (fun q => ψ (w' q)) = fun q => ψ (w (g q)) := funext fun q =>
    (existsUnique_nullVal hL hR he (g q)).unique (hg q ▸ hv' q) (hv (g q))
  change algebraMap T (Localization.AtPrime P) (etaExpr (R ^ 4) cf x w) =
    algebraMap T (Localization.AtPrime P) (etaExpr (R ^ 4) cf x w')
  rw [map_etaExpr _ hk, map_etaExpr _ hk]
  exact (etaExpr_comp cf x (fun q => ψ (w q)) g).symm.trans (congrArg _ hww.symm)
end GlobalTheory.EtaForm
