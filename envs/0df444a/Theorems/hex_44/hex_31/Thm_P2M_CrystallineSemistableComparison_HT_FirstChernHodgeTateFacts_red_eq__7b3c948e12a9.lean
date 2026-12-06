-- Prove2me | Theorems.hex_44.hex_31.Thm_P2M_CrystallineSemistableComparison_HT_FirstChernHodgeTateFacts_red_eq__7b3c948e12a9
-- name    : P2M_CrystallineSemistableComparison_HT_FirstChernHodgeTateFacts_red_eq__7b3c948e12a9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:15:24.499527+00:00
-- url     : https://prove2.me/theorems/44316030-c438-52e9-a6fe-0acddf441918
-- title:
--   P2 M Crystalline Semistable Comparison HT First Chern Hodge Tate Facts red eq  7b3c948e12a9: P2 M Crystalline Semistable Comparison HT First Chern Hodge Tate Facts red eq  7b3c948e12a9
-- statement:
--   The P2 M Crystalline Semistable Comparison HT First Chern Hodge Tate Facts red eq  7b3c948e12a9 construction uses the P2 M Crystalline Semistable Comparison HT First Chern Hodge Tate Facts red eq  7b3c948e12a9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/FirstChernHodgeTateCompat.lean#L200-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/FirstChernHodgeTateCompat.lean#L200-L214

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_f1.hex_9c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ClsZeroOfRep
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
import Definitions.hex_46.hex_ba.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LogarithmicDerivatives_CrystallineFirstChernExistsUnique
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_5f.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueIsFirstChernTorsionFree
import Definitions.hex_a3.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstChernPullback
import Definitions.hex_2f.hex_0d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompat
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb GlobalTheory.CompanionTheory
open CrystallineSemistableComparison.HT.FirstChernHodgeTateFacts
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {I : Ideal A} (γ : DividedPowers I) {X : Scheme.{0}}
  (q : X ⟶ Spec (CommRingCat.of O)) (l s : ℕ) (𝒱 : Set X.Opens)
variable {γ q l s 𝒱}
variable {R : Type} [CommRing R] {I' : Ideal R} {γ' : DividedPowers I'} {κ' : O →+* R ⧸ I'} {n : ℕ} (d : RedIn γ' κ' γ l n)
variable {Λ₀ : Type} [CommRing Λ₀] (c : Λ₀ →+* R) (lam : Λ₀ →+* A) (hc : ∀ a, d.ρ (c a) = Ideal.Quotient.mk _ (lam a))

theorem P2M_CrystallineSemistableComparison_HT_FirstChernHodgeTateFacts_red_eq__7b3c948e12a9 {D : E.LineData X} (h : sSup 𝒱 = ⊤) (Λ : Lf γ q l s 𝒱 D) (z : HG (TS γ q l s {⊤}) 1 2)
    (hz : Pb.Rep (sFil (TS γ q l s 𝒱) ((1 : ℕ) : ℤ)) (sFil _ (((1 : ℕ) : ℤ) + 1)) (zz Λ) (resG 𝒱 1 2 z))
    (x : CH.H (B.pdS ((B.schFn q).cr (nlBase R I' γ' l) rfl κ') c 1).fn 2)
    (hx : ∀ (C : Type 1) [Category.{0} C] (G : C ⥤ Thick ((B.schFn q).cr (nlBase R I' γ' l) rfl κ'))
      (Λ : B.CLift (q := q) (b := nlBase R I' γ' l) (ht := rfl) (κ := κ') G D),
      ∃ (z : CH.Cn (G ⋙ (B.pdS ((B.schFn q).cr (nlBase R I' γ' l) rfl κ') c 1).fn) 2) (hz : CH.d _ 2 z = 0),
        (∀ s, (show (B.pdS ((B.schFn q).cr (nlBase R I' γ' l) rfl κ') c 1).S _ from z s).1 = Λ.coc c (l * n) s) ∧
        (CH.cx _).cls z hz = (CH.Mor.restrict (B.pdS ((B.schFn q).cr (nlBase R I' γ' l) rfl κ') c 1).fn G).pull 2 x)
    (mm : CH.Mor (B.pdS ((B.schFn q).cr (nlBase R I' γ' l) rfl κ') c 1).fn
      (sq (stdI (TS γ q l s {⊤}) (some ((1 : ℕ) : ℤ)) ((l : A) ^ n)) (stdI (TS γ q l s {⊤}) (some (((1 : ℕ) : ℤ) + 1)) ((l : A) ^ n))) lam)
    (hmm : mm = redSub q s {⊤} d c lam hc 1) :
    redG' (TS γ q l s {⊤}) ((l : A) ^ n) 1 2 z = mm.pull 2 x := by sorry

alias «CrystallineSemistableComparison».«HT».«FirstChernHodgeTateFacts».«red_eq'» := P2M_CrystallineSemistableComparison_HT_FirstChernHodgeTateFacts_red_eq__7b3c948e12a9
