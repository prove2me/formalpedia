-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.chart_cover_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:57:23.882127+00:00
-- url     : https://prove2.me/submissions/c902ee0e-ec2b-41b4-b24a-7e09a0eaa13e

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitAtOfMulRight
import Definitions.hex_ce.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncModelFromLocalPatches
import Theorems.hex_95.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_chartQ_ratEval_mem
import Theorems.hex_a0.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_adjoin_insert_eq_invAdj
import Theorems.hex_e6.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_exists_sum_eq_one_of_span_eq_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
theorem _root_.solution {P : Type} (u : P → Ω → Prop) (hu0 : ∀ p h, u p h → h ≠ 0) (C B : Set P)
    (Pt Bd : Set (Subring Ω)) (x : Fin (N + 1) → Ω) (c : Fin (N + 1)) (e : ℕ)
    (bd : Ideal (MRing (fun _ : Unit => Fin (N + 1))))
    (h1 : ∀ p ∈ C, ∃ h ∈ chartQ x c, u p h ∧ ∃ (z : Fin e → invAdj (chartQ x c) h) (n : ℕ),
      IsSncPatch Pt Bd e (invAdj (chartQ x c) h) z n)
    (h2 : ∀ I : Ideal (chartQ x c), I.IsPrime → ∃ p ∈ C, ∀ s : chartQ x c, s ∉ I ↔ u p (s : Ω))
    (h3 : ∀ h, h ∈ chartQ x c → h ≠ 0 → ∀ q : Ideal (invAdj (chartQ x c) h), q.IsPrime →
      ∃ p ∈ C, (∀ s : invAdj (chartQ x c) h, s ∉ q ↔ u p (s : Ω)) ∧
        ∀ (z : Fin e → invAdj (chartQ x c) h) (n : ℕ), IsSncPatch Pt Bd e (invAdj (chartQ x c) h) z n →
          (p ∈ B ↔ ∃ i : Fin e, (i : ℕ) < n ∧ z i ∈ q))
    (h4 : ∀ p ∈ C, (p ∈ B ↔ ∀ g ∈ bd, ¬ u p (ratEval x c g))) :
    ∃ (m : ℕ) (f a : Fin m → Ω), (∀ l, f l ∈ chartQ x c) ∧ (∀ l, a l ∈ chartQ x c) ∧
      ∑ l, a l * f l = 1 ∧ ∀ l, f l ≠ 0 → ∀ S : Subalgebra ℚ Ω,
        S = Algebra.adjoin ℚ (insert (f l)⁻¹ (Set.range fun j => x j / x c)) →
        Algebra.Smooth ℚ S ∧ ∃ (z : Fin e → S) (n : ℕ), n ≤ e ∧
          LinearIndependent S (fun i => KaehlerDifferential.D ℚ S (z i)) ∧
          Submodule.span S (Set.range fun i => KaehlerDifferential.D ℚ S (z i)) = ⊤ ∧
          ∀ q : Ideal S, q.IsPrime →
            ((∀ g ∈ bd, ∀ s : S, (s : Ω) = ratEval x c g → s ∈ q) ↔
              ∃ i : Fin e, (i : ℕ) < n ∧ z i ∈ q) := by
  let T : Set (chartQ x c) := {t | (t : Ω) ≠ 0 ∧ ∃ (z : Fin e → invAdj (chartQ x c) (t : Ω)) (n : ℕ),
    IsSncPatch Pt Bd e (invAdj (chartQ x c) (t : Ω)) z n}
  have hT : Ideal.span T = ⊤ := by
    by_contra hne
    obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨p, hp, hs⟩ := h2 I hI.isPrime
    obtain ⟨h, hh, hu, z, n, hz⟩ := h1 p hp
    have hmem : (⟨h, hh⟩ : chartQ x c) ∈ T := ⟨hu0 p h hu, z, n, hz⟩
    exact (hs ⟨h, hh⟩).2 hu (hle (Ideal.subset_span hmem))
  obtain ⟨m, f, a, hf, hsum⟩ := exists_sum_eq_one_of_span_eq_top T hT
  refine ⟨m, fun l => f l, fun l => a l, fun l => (f l).2, fun l => (a l).2, ?_, ?_⟩
  · have := congrArg (Subtype.val) hsum
    simpa using this
  · intro l hl S hS
    rw [adjoin_insert_eq_invAdj] at hS
    subst hS
    obtain ⟨-, z, n, hz⟩ := hf l
    refine ⟨hz.smooth, z, n, hz.le, hz.li, hz.span, fun q hq => ?_⟩
    obtain ⟨p, hp, hs, hb⟩ := h3 _ (f l).2 hl q hq
    rw [← hb z n hz, h4 p hp]
    constructor
    · intro H g hg hu
      exact (hs ⟨ratEval x c g, le_invAdj _ _ (chartQ_ratEval_mem x c g)⟩).2 hu (H g hg _ rfl)
    · intro H g hg s hsg
      by_contra hn
      exact H g hg (hsg ▸ (hs s).1 hn)
end GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
