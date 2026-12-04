-- Prove2me | Theorems.hex_24.hex_10.Thm_GlobalTheory_WachMap_red_frob
-- name    : GlobalTheory.WachMap.red_frob
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:13:58.062967+00:00
-- url     : https://prove2.me/theorems/2410ca12-2343-5ca1-b9ca-84abb049bc4e
-- title:
--   Wach Map: red frob
-- statement:
--   The Wach Map construction uses the red frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWachModuleMapMatrixReductionComm.lean#L146-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWachModuleMapMatrixReductionComm.lean#L146-L178

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_3c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WachRingFactsUnramifiedLevelOneStatement
import Definitions.hex_4a.hex_9e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HeckeLFunctionIdealEulerProduct
import Definitions.hex_c3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWachModuleMapMatrixReductionComm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
open GlobalTheory GlobalTheory.WachMap
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {L O : Type} [Field L] [Algebra Qp L]
    [CommRing O] [Algebra O L] [TopologicalSpace L] {v : AddValuation L (WithTop ℚ)} {f : ℕ}
    (W : LocWach PD L O v f)
variable {T T' : LocLat G Qp L O} {n n' : ℕ}
  (b : Module.Basis (Fin n) (LetA O f) ↥(W.N T)) (b' : Module.Basis (Fin n') (LetA O f) ↥(W.N T'))
  {l : ℕ} [Fact l.Prime] [Algebra ℤ_[l] O]
variable {F : Type} [Field F] [Algebra ℤ_[l] F] [CharP F l] (red : O →+* F)

theorem GlobalTheory.WachMap.red_frob (hl : l ≠ 2) (hred : ∀ z : ℤ_[l], red (algebraMap ℤ_[l] O z) = algebraMap ℤ_[l] F z)
    (hφ : ∀ a, W.φ₀ a = phi l O a) (g : LatHom T.L T'.L) (P : ZMod f → Mx O⟦X⟧ n n) (P' : ZMod f → Mx O⟦X⟧ n' n')
    (A : ZMod f → Mx O⟦X⟧ n' n)
    (hP : ∀ k, W.φD T (b k : W.DD T) = ∑ m, (fun i => inc l O (P i m k) : LetA O f) • (b m : W.DD T))
    (hP' : ∀ k, W.φD T' (b' k : W.DD T') = ∑ m, (fun i => inc l O (P' i m k) : LetA O f) • (b' m : W.DD T'))
    (hA : ∀ k, W.map g (b k : W.DD T) = ∑ m, (fun i => inc l O (A i m k) : LetA O f) • (b' m : W.DD T'))
    (i : ZMod f) :
    (P' i).map (PowerSeries.map red) * ((A (i - 1)).map (PowerSeries.map red)).map (frob0 l) =
      (A i).map (PowerSeries.map red) * (P i).map (PowerSeries.map red) := by sorry
