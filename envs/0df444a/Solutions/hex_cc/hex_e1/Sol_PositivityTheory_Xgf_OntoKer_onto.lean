-- Prove2me | solution 1 for PositivityTheory.Xgf.OntoKer.onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:05:39.733676+00:00
-- url     : https://prove2.me/submissions/dc767193-fc44-428c-a287-b3abf841c57a

import Definitions.hex_a1.hex_1e.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GOntoA
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_bb.hex_21.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GOntoKer
import Theorems.hex_bd.hex_f7.Thm_PositivityTheory_Xgf_OntoKer_map_sum_prod
import Theorems.hex_d3.hex_7d.Thm_P2M_PositivityTheory_Xgf_OntoKer___bij_07b785d6d00b
import Theorems.hex_fa.hex_eb.Thm_P2M_PositivityTheory_Xgf_OntoKer___inj_f01c96371b08
import Theorems.hex_81.hex_66.Thm_PositivityTheory_Xgf_OntoKer_tie_pt
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_57.hex_99.Thm_PositivityTheory_Xgf_OntoKer_exists_coeffs
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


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
set_option maxHeartbeats 100000
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.OntoKer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty} {i : Fin FU.n}
  {Z : ∀ b : Bool, Curve0 H (sgnRt H b)} {P : (FU.Di i).La →+ (Fin g → ℂ)} {hP : IsPeriod (FU.Di i) ty P}
  (X : CMPack Z c FU i hP)
namespace PositivityTheory.Xgf.OntoKer
theorem _root_.solution (N : ℕ) (b : Fin g → Bool) (a : ∀ k, PureType.lat hP (sgnRt H (b k))) (hN0 : 0 < N)
    (hN : ∀ y : (FU.Di i).La, N • y ∈ Submodule.span (OK H) (Set.range fun k => (a k : (FU.Di i).La)))
    (y : Over.mk (sC X) ⟶ X.B.t.G) :
    ∃ x : ∀ k, Over.mk (sC X) ⟶ (X.C (b k)).P.A, y = (List.ofFn fun k => x k ≫ X.ψ (b k) (a k)).prod := by
  obtain ⟨x0, rfl⟩ := (Φ_bij X).2 y
  obtain ⟨z0, hz0⟩ := FU.ex_onto i P hP (Ψ X x0)
  obtain ⟨cc, hcc⟩ := exists_coeffs hP b a N hN0 hN z0
  choose xk hxk using fun k => (Φ_bij X).2 (qC X (b k) (cc k) ≫ X.ψ (b k) (a k))
  refine ⟨fun k => qC X (b k) (cc k), ?_⟩
  have e1 : x0 = (List.ofFn xk).prod := by
    apply Ψ_inj X
    rw [map_list_prod, List.map_ofFn, ← hz0, hcc, map_sum_prod (FU.ex i P) (FU.ex_add i P hP)]
    congr 1
    refine List.ofFn_inj.2 (funext fun k => ?_)
    exact (tie_pt X (b k) (a k) (cc k) (xk k) (hxk k)).symm
  rw [e1, map_list_prod, List.map_ofFn]
  congr 1
  exact List.ofFn_inj.2 (funext hxk)
end PositivityTheory.Xgf.OntoKer
