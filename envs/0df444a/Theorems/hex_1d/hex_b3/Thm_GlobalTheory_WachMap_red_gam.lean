-- Prove2me | Theorems.hex_1d.hex_b3.Thm_GlobalTheory_WachMap_red_gam
-- name    : GlobalTheory.WachMap.red_gam
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:13:44.199053+00:00
-- url     : https://prove2.me/theorems/1db3eb4e-0647-5ef8-be17-c59cdc8dc061
-- title:
--   Wach Map: red gam
-- statement:
--   The Wach Map construction uses the red gam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWachModuleMapMatrixReductionComm.lean#L182-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWachModuleMapMatrixReductionComm.lean#L182-L216

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_3c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WachRingFactsUnramifiedLevelOneStatement
import Definitions.hex_4a.hex_9e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HeckeLFunctionIdealEulerProduct
import Definitions.hex_c3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWachModuleMapMatrixReductionComm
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
omit [Algebra ℤ_[l] F]

theorem GlobalTheory.WachMap.red_gam (hl : l ≠ 2) (γ : W.Gam) (u : ℤ_[l]) (un : O⟦X⟧) (hun : IsUn l O u un)
    (hγ : ∀ a, W.γ₀ γ a = act l O u a) (g : LatHom T.L T'.L) (D : ZMod f → Mx O⟦X⟧ n n)
    (D' : ZMod f → Mx O⟦X⟧ n' n') (A : ZMod f → Mx O⟦X⟧ n' n)
    (hD : ∀ k, W.γD T γ (b k : W.DD T) =
      ∑ m, (fun i => inc l O ((1 + (X : O⟦X⟧) • D i) m k) : LetA O f) • (b m : W.DD T))
    (hD' : ∀ k, W.γD T' γ (b' k : W.DD T') =
      ∑ m, (fun i => inc l O ((1 + (X : O⟦X⟧) • D' i) m k) : LetA O f) • (b' m : W.DD T'))
    (hA : ∀ k, W.map g (b k : W.DD T) = ∑ m, (fun i => inc l O (A i m k) : LetA O f) • (b' m : W.DD T'))
    (i : ZMod f) :
    (1 + (X : F⟦X⟧) • (D' i).map (PowerSeries.map red)) *
        ((A i).map (PowerSeries.map red)).map (gam0 0 (PowerSeries.map red un)) =
      (A i).map (PowerSeries.map red) * (1 + (X : F⟦X⟧) • (D i).map (PowerSeries.map red)) := by sorry
