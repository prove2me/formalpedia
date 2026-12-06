-- Prove2me | solution 1 for GlobalTheory.TopSteps.FinSummand.summand_of_crys
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:03:23.186394+00:00
-- url     : https://prove2.me/submissions/dc512f77-95b9-4b87-ba3e-0a56f0c4d3e5

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_bc.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryMemBlochKatoCocycles
import Definitions.hex_04.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCastPowNeZero
import Definitions.hex_66.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankSplit
import Definitions.hex_35.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsComplOfSaturated
import Definitions.hex_eb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantsStableLatticeModIrreducibleEqBot
import Theorems.hex_42.hex_5d.Thm_GlobalTheory_TopSteps_FinSummand_codim_fil_zero
import Theorems.hex_86.hex_b0.Thm_GlobalTheory_TopSteps_FinSummand_exists_isCompl_of_saturated
import Theorems.hex_5d.hex_50.Thm_GlobalTheory_TopSteps_FinSummand_finrank_h1fT
import Theorems.hex_55.hex_0e.Thm_GlobalTheory_TopSteps_FinSummand_h1fT_saturated
import Theorems.hex_ba.hex_66.Thm_GlobalTheory_TopSteps_FinSummand_invariants_stableLattice_mod_irreducible_eq_bot
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.FinSummand
open Module TensorProduct
open GlobalTheory.AdmLoc Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL]
theorem solution [TopologicalSpace Qp] [TopologicalSpace LL] [CompactSpace G]
    (hO : GoodO (Qp := Qp) LL O) (hBK : Formalism.MainNotions.LocalSituation.bkADim PD) (hF : Formalism.MainNotions.LocalSituation.fontCore PD)
    {n : ℕ} [NeZero n] (emb : ZMod n → (K₀ →ₐ[Qp] LL)) (hemb : Function.Bijective emb)
    (hK : Function.Bijective (algebraMap K₀ K)) (hn : n = finrank Qp K) (T : LocLat G Qp LL O)
    (hT : IsOpen (T.L.T : Set T.V)) (U : ZMod n → Multiset ℤ) (hU : CrysWith PD emb T.ρ U)
    {lam : O} (hlam : Irreducible lam)
    (h0 : (coefRep (latRep T.L) (O ⧸ Ideal.span {lam})).invariants = ⊥) (hfin : Module.Finite O (LatticeCohomology T.L)) :
    (∃ C : Submodule O (LatticeCohomology T.L), IsCompl (latticeFiniteCohomology PD T.L) C) ∧
      finrank O ↥(latticeFiniteCohomology PD T.L) = ∑ i, Multiset.card ((U i).filter (· < 0)) := by
  obtain ⟨_, _, _⟩ := hO.1
  refine ⟨exists_isCompl_of_saturated _ (h1fT_saturated PD T.L), ?_⟩
  let A : GRep G Qp LL O := { V := T.V, ρ := T.ρ, cont := T.cont }
  obtain ⟨-, ⟨hD, -⟩, hdR⟩ := hF LL O hO A
  haveI : Module.Finite LL ↥(DdR PD T.ρ) := hD
  have h1 : (finrank LL (FiniteCohomology PD T.ρ) : ℤ) = finrank LL ↥(H0V T.ρ) +
      ((finrank LL ↥(DdR PD T.ρ) : ℤ) - finrank LL ↥(DdR PD T.ρ ⊓ FilV PD (LL := LL) (V := T.V) 0)) :=
    hBK LL O hO A (hdR hU.1)
  rw [invariants_stableLattice_mod_irreducible_eq_bot T.L hlam h0, finrank_bot, codim_fil_zero PD emb hemb hK hn U hU.2, Nat.cast_zero,
    zero_add] at h1
  rw [finrank_h1fT PD T.L hT]
  exact_mod_cast h1
