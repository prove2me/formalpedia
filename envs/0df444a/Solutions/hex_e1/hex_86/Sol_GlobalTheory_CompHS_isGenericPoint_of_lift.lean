-- Prove2me | solution 1 for GlobalTheory.CompHS.isGenericPoint_of_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:47:17.52852+00:00
-- url     : https://prove2.me/submissions/6110af6e-fa48-4c75-82f8-174e3fc40898

import Mathlib
import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyCuspFrame
import Definitions.hex_38.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageIdealEqConeIdealOfGeneric
import Definitions.hex_79.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingSectionsFiniteType
import Definitions.hex_f6.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AsIdealSpMapClosedPoint
import Theorems.hex_00.hex_4a.Thm_GlobalTheory_CompHS_specializes_ptY_genFr
import Theorems.hex_3a.hex_55.Thm_GlobalTheory_Adelic_le_iff_ptOf_mem
import Theorems.hex_32.hex_07.Thm_GlobalTheory_Adelic_ptOf_comp
import Theorems.hex_52.hex_84.Thm_GlobalTheory_Adelic_ptOf_resPt
import Theorems.hex_e3.hex_b2.Thm_GlobalTheory_Adelic_valR_ne_zero_iff
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_82.hex_39.Thm_GlobalTheory_FlatLine_idem_mem_suppOn
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover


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
theorem _root_.solution (h : GenFrEx Xo c) {z : Sp (Om Z) ⟶ M.X} (hz : z ≫ toFlag M = X.ptY (genFr h Z))
    (hO : ⊤ ≤ z ⁻¹ᵁ M.off) : IsGenericPoint (ptOf z) Set.univ := by
  refine Set.eq_univ_of_univ_subset ?_
  rw [← M.dense.closure_eq]
  refine closure_minimal (fun y hy => ?_) isClosed_closure
  refine specializes_iff_mem_closure.1 ?_
  have hy' : y ∈ M.opn := hy
  have hyU : M.σ y ∈ U₀ X Z := hy'
  have hF : toFlag M y ∈ flagOpen X := hyU
  have hY : toFlag M y ∈ X.π ⁻¹ᵁ barComp Y Z := (M.σ y).2
  have hO' : ⊤ ≤ (resPt y ≫ toFlag M) ⁻¹ᵁ flagOpen X := by
    refine (le_iff_ptOf_mem _ _).2 ?_
    rw [ptOf_comp, ptOf_resPt]
    exact hF
  obtain ⟨_, hch⟩ := exists_chartFr _ hO'
  obtain ⟨k, hk⟩ := Opens.mem_iSup.1 (X.F.cover.ge (Set.mem_univ (toFlag M y)))
  have hk' : ⊤ ≤ (resPt y ≫ toFlag M) ⁻¹ᵁ X.F.U k := by
    refine (le_iff_ptOf_mem _ _).2 ?_
    rw [ptOf_comp, ptOf_resPt]
    exact hk
  obtain ⟨Q, hQ⟩ := hch k hk'
  have e : resPt y ≫ toFlag M = X.ptY Q := FlagCover.eq_ptY hQ.lies
  have hQZ : LiesOn Z Q := by
    refine (ptY_le_iff X Z Q).1 ((le_iff_ptOf_mem _ _).2 ?_)
    rw [← e, ptOf_comp, ptOf_resPt]
    exact hY
  have sp := specializes_ptY_genFr X Z h Q hQZ
  rw [← hz, ← e, ptOf_comp, ptOf_comp, ptOf_resPt] at sp
  have : IsOpenImmersion (M.opn.ι ≫ M.σ) := by
    rw [← morphismRestrict_ι]
    have := M.iso
    infer_instance
  have hg : IsOpenImmersion (M.opn.ι ≫ toFlag M) := by
    rw [toFlag, ← Category.assoc]
    infer_instance
  have hz' : ptOf z ∈ M.opn := by
    have := (le_iff_ptOf_mem _ _).1 hO
    rwa [M.off_eq] at this
  have sp' : (⟨ptOf z, hz'⟩ : M.opn) ⤳ ⟨y, hy'⟩ :=
    (M.opn.ι ≫ toFlag M).isOpenEmbedding.isInducing.specializes_iff.1 sp
  exact sp'.map continuous_subtype_val
end GlobalTheory.CompHS
