-- Prove2me | Theorems.hex_33.hex_35.Thm_GlobalTheory_FreeCoh_free_and_tensIso
-- name    : GlobalTheory.FreeCoh.free_and_tensIso
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:54:04.079424+00:00
-- url     : https://prove2.me/theorems/33358e6c-41be-4b4b-80f9-b96a64ec89f7
-- title:
--   Free Coh: free and tens Iso
-- statement:
--   The Free Coh construction uses the free and tens Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowSmulEqZero.lean#L345-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowSmulEqZero.lean#L345-L397

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_cc.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteResidueField
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_da.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardH1LocalEulerFormulaStatement
import Definitions.hex_cf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticePowSmulNhdsZeroBasisStatement
import Definitions.hex_d0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdicallyCompleteLatticeReductionActionStatement
import Definitions.hex_f3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeTwistExactSequenceCohomologyStatement
import Definitions.hex_49.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowSmulEqZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AdmLoc Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Filter Topology
open scoped TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open ReciprocityTheory.Def (Z1 H1 H2 B1 d0)
noncomputable section
open GlobalTheory GlobalTheory.FreeCoh
variable {G LL O V : Type} [Group G] [TopologicalSpace G] [Field LL] [CommRing O] [Algebra O LL]
  [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousConstSMul LL V] {ρ : Representation LL G V}
  (L : Lattice (O := O) ρ) (χ : G →* Oˣ) (lam : O)
variable {L lam}

theorem GlobalTheory.FreeCoh.free_and_tensIso [ContinuousMul G] [IsDomain O] [IsDiscreteValuationRing O] (hi : Irreducible lam)
    [IsAdicComplete (Ideal.span {lam}) O] [Finite (O ⧸ Ideal.span {lam})] (hB : AdicBasis L lam)
    (hc : ∀ v, Continuous fun g => twistRep ρ (chiLL LL χ⁻¹) g v) (hl : algebraMap O LL lam ≠ 0)
    (h0 : (twCoef (latRep L) χ (O ⧸ Ideal.span {lam})).invariants = ⊥)
    (h2 : Subsingleton (H2 (twCoef (latRep L) χ (O ⧸ Ideal.span {lam})) ⊤)) {n : ℕ}
    (h1 : Finite (↥L.T ⊗[O] (O ⧸ Ideal.span {lam})) →
      (∀ m, IsLocallyConstant fun g => twCoef (latRep L) χ (O ⧸ Ideal.span {lam}) g m) →
      Nat.card (H1 (twCoef (latRep L) χ (O ⧸ Ideal.span {lam})) ⊤) =
        Nat.card (↥L.T ⊗[O] (O ⧸ Ideal.span {lam})) ^ n) :
    (Module.Free O (H1tw L χ) ∧ Module.Finite O (H1tw L χ) ∧
      Module.finrank O (H1tw L χ) = Module.finrank O ↥L.T * n) ∧
    ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X], TensIso L χ X := by sorry
