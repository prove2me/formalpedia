-- Prove2me | solution 2 for GlobalTheory.CuspEmb.deg1Equiv_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:06:10.952571+00:00
-- url     : https://prove2.me/submissions/b6dde8a5-1a07-4f0f-ae8d-1d7e5cfe77bd

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_a5.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LactMemDomOfIsom
import Definitions.hex_15.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbedsInRegularRepresentationCopiesOfGroupDetermStatement
import Definitions.hex_f3.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormIndependentTranslatesStatement
import Definitions.hex_ee.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelCuspFormsPullMemStatement
import Definitions.hex_30.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelCuspFormsMulMemAddWeightStatement
import Definitions.hex_2e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelCuspFormsRestrictHolInvariantStatement
import Definitions.hex_f3.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCocyclePullbackRepresentationStatement
import Definitions.hex_76.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialCHolInvariantMemNonZeroDivisorsStatement
import Definitions.hex_0c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedPullbackPolynomialRightActionOfCocycleStatement
import Definitions.hex_b6.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelCuspFormsEmbedRegularRepresentationCopie
import Theorems.hex_16.hex_1e.Thm_Formalism_E_FockPermanent_deg1
import Theorems.hex_c8.hex_a4.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_monomial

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
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn
open GlobalTheory GlobalTheory.CuspEmb
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {U C : Type} [Group U] [MulAction U C]
theorem solution (M : TwoLevels E r U C) (W : Submodule ℂ (C → M.dom → ℂ)) (hW : ∀ f ∈ W, f ∈ HA M) (f : W) :
    ((deg1Equiv M W hW f : deg1 M W) : Polynomial (HA M)) = Polynomial.monomial 1 ⟨f, hW f f.2⟩ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Polynomial.monomial; first | rfl | simp_all | ring | omega | grind | aesop)
