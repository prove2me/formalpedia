-- Prove2me | Theorems.hex_33.hex_9b.Thm_GlobalTheory_HilbAff_Locus_bad_nat
-- name    : GlobalTheory.HilbAff.Locus.bad_nat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T06:59:44.684805+00:00
-- url     : https://prove2.me/theorems/339b0eed-d09b-5062-a509-2fda24db3be7
-- title:
--   Locus: bad nat
-- statement:
--   The Locus construction uses the bad nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenAffineHilbertChartBasicLocus.lean#L75-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenAffineHilbertChartBasicLocus.lean#L75-L94

import Mathlib
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapBcComp
import Definitions.hex_2e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackPbMap
import Definitions.hex_7b.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_Affine
import Definitions.hex_6a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeModuleComplementSupportCompact
import Definitions.hex_0d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveLinearCombinationOfRankAtStalkStatement
import Definitions.hex_73.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportQuotientSpanIffOfIsPushoutStatement
import Definitions.hex_81.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsFiniteFlatRankOfFiniteFlatStatement
import Definitions.hex_7c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenAffineHilbertChartBasicLocus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GlobalTheory GlobalTheory.HilbAff GlobalTheory.HilbAff.Locus
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {r N : ℕ}

theorem GlobalTheory.HilbAff.Locus.bad_nat (e : Module.Basis (Fin N) A B) (σ : Fin r ↪ Fin N) {T T' : Scheme.{0}}
    (a : T' ⟶ T) (y : (functor A B r).obj (op T)) (U : T.Opens) (hU : IsAffineOpen U)
    (U' : T'.Opens) (hU' : IsAffineOpen U') (h : U' ≤ a ⁻¹ᵁ U) (x : T') (hx : x ∈ U') :
    hU'.primeIdealOf ⟨x, hx⟩ ∈ bad e σ ((functor A B r).map a.op y) U' ↔
      hU.primeIdealOf ⟨a x, h hx⟩ ∈ bad e σ y U := by sorry
