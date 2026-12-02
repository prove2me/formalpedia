-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_DFD_dfd_closure_A__09b17b8ab2bf
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:39:05.699204+00:00
-- url     : https://prove2.me/submissions/6bbb171a-31ea-40d8-9862-ad00483d1b0c

import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_35.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_AlgebraMapMemInvariants
import Definitions.hex_11.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DfdPsZero
import Definitions.hex_2e.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LemGBInImgIff
import Definitions.hex_80.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Pi0MemADelta
import Definitions.hex_4e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_PpLeHLD
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.DFD
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
theorem _root_.solution {x : LetA O n}
    (hx : x ∈ Submonoid.closure {x : LetA O n | ∃ k ≥ 1, x = ps W k}) : x ∈ W.AΔ  := by
  have hφA : ∀ a ∈ W.AΔ, W.φA a ∈ W.AΔ := by
    intro a ha δ hδ
    funext i
    have h1 : W.γ₀ δ (a (i - 1)) = a (i - 1) := congrFun (ha δ hδ) (i - 1)
    show W.γ₀ δ (W.φ₀ (a (i - 1))) = W.φ₀ (a (i - 1))
    rw [← W.γ₀_comm, h1]
  have hpow : ∀ (s : ℕ) (y : LetA O n), y ∈ W.AΔ → (W.φA ^ s) y ∈ W.AΔ := by
    intro s
    induction s with
    | zero => intro y hy; simpa using hy
    | succ s ih =>
      intro y hy
      have : (W.φA ^ (s + 1)) y = W.φA ((W.φA ^ s) y) := by rw [pow_succ']; rfl
      rw [this]
      exact hφA _ (ih y hy)
  have hps : ∀ k : ℕ, ps W k ∈ W.AΔ := by
    intro k
    unfold ps qA lA
    exact hpow k _ (W.AΔ.add_mem (Formalism.MainNotions.N.FrobeniusPowerSeries.GS.π₀_mem W) (W.AΔ.natCast_mem _))
  have hle : Submonoid.closure {x : LetA O n | ∃ k ≥ 1, x = ps W k} ≤ W.AΔ.toSubmonoid :=
    Submonoid.closure_le.mpr (by rintro _ ⟨k, _, rfl⟩; exact hps k)
  exact hle hx



