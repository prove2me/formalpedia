-- Prove2me | solution 1 for GlobalTheory.BigOn.char_charOf
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:32:36.721677+00:00
-- url     : https://prove2.me/submissions/badc786e-e0da-4892-a93f-ba1242bb39f1

import Mathlib
import Definitions.hex_f3.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalOf
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_d4.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCond
import Definitions.hex_ea.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceLatticeLeThetaLatticeAtPlace
import Definitions.hex_27.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodLiftOnto
import Definitions.hex_9e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaLiftAdjointScalarOnPart
import Definitions.hex_1a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReScalNonzeroIndexPlaceIff
import Theorems.hex_9a.hex_d7.Thm_GlobalTheory_BigOn_isChain_reScal
import Theorems.hex_73.hex_71.Thm_GlobalTheory_BigOn_isFam_reScal
import Theorems.hex_32.hex_af.Thm_GlobalTheory_BigOn_isGrp_reScal
import Theorems.hex_48.hex_31.Thm_GlobalTheory_BigOn_isLev_reScal
import Theorems.hex_4b.hex_db.Thm_GlobalTheory_BigOn_isModels_reScal
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_BigOn_isThP_rescale
import Theorems.hex_37.hex_49.Thm_GlobalTheory_BigOn_isTup_reScal
import Theorems.hex_a4.hex_27.Thm_GlobalTheory_ScalChoice_exists_isScal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links
open Formalism.IndefR.Cx Formalism.IndefR.FWT Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.FormTies GlobalTheory.BigOn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
open GlobalTheory GlobalTheory.BigOn
theorem solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), R.toLevCh.Is A.μ0 → R.IsGrp F → R.IsFam → R.IsModels → R.IsChain → R.IsThP → R.IsTup F → (charOf R F).Char F := by
  intro D G _ _ Pl0 T0 A Ks _ _ _ R F h1 h2 h3 h4 h5 h6 h7
  obtain ⟨lam, kap, hs⟩ := GlobalTheory.ScalChoice.exists_isScal D G Pl0 T0 A Ks R F
  have hex : ∃ q : (type_of% R.lam) × ℝ, (reScal R q.1 q.2).Char F :=
    ⟨(lam, kap), isLev_reScal R lam kap h1, isGrp_reScal R F lam kap h2, isFam_reScal R lam kap h3,
      isModels_reScal R lam kap h4, isChain_reScal R lam kap h5, isThP_rescale R lam kap h6, hs,
      isTup_reScal R F lam kap h7⟩
  exact Classical.epsilon_spec hex
