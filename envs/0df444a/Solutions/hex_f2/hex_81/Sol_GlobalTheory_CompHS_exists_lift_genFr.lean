-- Prove2me | solution 1 for GlobalTheory.CompHS.exists_lift_genFr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:30:21.330484+00:00
-- url     : https://prove2.me/submissions/032e0ac9-9a08-481e-8f35-7274d9c851a1

import Mathlib
import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyCuspFrame
import Definitions.hex_38.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageIdealEqConeIdealOfGeneric
import Definitions.hex_79.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingSectionsFiniteType
import Definitions.hex_f6.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AsIdealSpMapClosedPoint
import Theorems.hex_3a.hex_55.Thm_GlobalTheory_Adelic_le_iff_ptOf_mem
import Theorems.hex_32.hex_07.Thm_GlobalTheory_Adelic_ptOf_comp
import Theorems.hex_52.hex_84.Thm_GlobalTheory_Adelic_ptOf_resPt
import Theorems.hex_e3.hex_b2.Thm_GlobalTheory_Adelic_valR_ne_zero_iff
import Theorems.hex_e9.hex_c2.Thm_GlobalTheory_AllWt_liesOn_genFr
import Theorems.hex_14.hex_76.Thm_GlobalTheory_CompHS_Modif_existsUnique_lift
import Theorems.hex_82.hex_39.Thm_GlobalTheory_FlatLine_idem_mem_suppOn
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id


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
open GlobalTheory GlobalTheory.CompHS
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.TangentOrigin GlobalTheory.Vanishing GlobalTheory.Vanishing.H0 GlobalTheory.HermTools GlobalTheory.HilbertSamuel
open GlobalTheory.AllWt (Psi secZ exOf wtOf cuspOn latOn normOn petOn GoodOn suppOn LiesOn LiesOff)
open GlobalTheory.FlagMod (FlagCover FlagModel Frames frX ev)
open GlobalTheory.FlagTan (dimFlag psiSet TIx IsTanFrame)
open GlobalTheory.CompHt (hodgeWt uPrime genVal)
open GlobalTheory.Adelic (ptOf le_iff_ptOf_mem ptOf_comp resPt ptOf_resPt valR_ne_zero_iff LinSys)
open GlobalTheory.FlatLine (idem evR_idem idem_mem_suppOn)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {Y : Model Xo c (RingHom.id c.F)} (X : FlagCover Y) (Z : Comp Xo c)
variable {X Z} (M : Modif (str₀ X Z) (U₀ X Z) (dimFlag Dw))
namespace GlobalTheory.CompHS
theorem _root_.solution (h : GenFrEx Xo c) :
    ∃ z : Sp (Om Z) ⟶ M.X, z ≫ toFlag M = X.ptY (genFr h Z) ∧ ⊤ ≤ z ⁻¹ᵁ M.off := by
  have h1 : ⊤ ≤ X.ptY (genFr h Z) ⁻¹ᵁ (X.π ⁻¹ᵁ barComp Y Z) := (ptY_le_iff X Z _).2 (GlobalTheory.AllWt.liesOn_genFr h Z)
  have hr : Set.range (X.ptY (genFr h Z)) ⊆ Set.range (inc₀ X Z) := by
    rintro _ ⟨s, rfl⟩; exact ⟨⟨_, h1 (Set.mem_univ s)⟩, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w ≫ inc₀ X Z = X.ptY (genFr h Z) := ⟨_, IsOpenImmersion.lift_fac _ _ hr⟩
  have hU : ⊤ ≤ w ⁻¹ᵁ U₀ X Z := fun s _ => by
    show (w ≫ inc₀ X Z) s ∈ flagOpen X
    rw [hw, ← X.pt_inc]
    exact (top_le_inc X) (Set.mem_univ _)
  obtain ⟨z, hz, -⟩ := M.existsUnique_lift w hU
  refine ⟨z, by rw [toFlag, ← Category.assoc, hz, hw], fun s _ => ?_⟩
  rw [M.off_eq]
  show (z ≫ M.σ) s ∈ U₀ X Z
  rw [hz]
  exact hU (Set.mem_univ s)
end GlobalTheory.CompHS
