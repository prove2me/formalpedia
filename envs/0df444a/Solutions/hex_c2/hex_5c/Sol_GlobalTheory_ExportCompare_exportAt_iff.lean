-- Prove2me | solution 1 for GlobalTheory.ExportCompare.exportAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:56:33.605643+00:00
-- url     : https://prove2.me/submissions/f1ef80eb-156a-4d51-b231-4e964e90073d

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_c9.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ToricLatticeDenominators
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_0d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodPartMemBasisSeries
import Theorems.hex_21.hex_09.Thm_GlobalTheory_ExportCompare_jointSpan_eq
import Theorems.hex_41.hex_f0.Thm_GlobalTheory_ExportCompare_partBAt_iff
import Theorems.hex_bd.hex_fa.Thm_GlobalTheory_ExportCompare_ATheta_eq
import Theorems.hex_b7.hex_66.Thm_GlobalTheory_ExportCompare_eTh_isLatIn
import Theorems.hex_be.hex_dd.Thm_GlobalTheory_ExportCompare_isBasisSeries_of_basisOf
import Theorems.hex_dd.hex_f0.Thm_GlobalTheory_ExportCompare_basisOf_of_isBasisSeries
import Theorems.hex_34.hex_91.Thm_GlobalTheory_ExportCompare_partA_of_partAT
import Theorems.hex_15.hex_90.Thm_GlobalTheory_ExportCompare_psiOk_union_iff
import Theorems.hex_58.hex_db.Thm_GlobalTheory_ExportCompare_disjoint_levs_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportCompare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  (bkP : BKPh X)
variable (Y : NExp D.R D.host D.what₂ D.LL0 N X) (E : Formalism.MainNotions.IntegralHeckeForms.ExpDat Y)
open Classical
namespace GlobalTheory.ExportCompare
theorem _root_.solution (E : Formalism.MainNotions.IntegralHeckeForms.ExpDat bkP.ex) (N0 : X.Tw → ℕ) (i : X.Tw)
    (hE : ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b, E.Dat0 i j b = Set.univ) (hQ : AwaySpans bkP.ex i) :
    ToricLatticeDenominators.exportAt bkP N0 i ↔ (SetHyp bkP i → RankAt bkP.ex E i) ∧ exportAll bkP bkP.ex E N0 i := by
  have key : ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b, ∀ {n : ℕ} (d : Fin n → bkP.ex.Dat i j b),
      ToricLatticeDenominators.IsBasisSeries bkP.ex i j b d → ∀ {A Q : Finset (PlE D.host)} {k' : ℕ}
      {ψ' : X.RCG i Q →* (X.Ok i k')ˣ}, PsiOk i A Q k' ψ' → ∀ (ψ : GE N →* (X.Ok i k')ˣ) (ε : ℝ),
      (ToricLatticeDenominators.partBAt bkP.ex i j b k' Q ψ ε ↔
        Formalism.MainNotions.IntegralHeckeForms.IdxAt bkP.ex i j b (Formalism.MainNotions.IntegralHeckeForms.SgJ bkP.ex E i j b) k' Q ψ ε ∧
        Formalism.MainNotions.IntegralHeckeForms.IsLatIn (Formalism.MainNotions.IntegralHeckeForms.eThPsi bkP.ex i j b k' Q ψ (Formalism.MainNotions.IntegralHeckeForms.SgJ bkP.ex E i j b))
          (((Formalism.MainNotions.IntegralHeckeForms.V0 bkP.ex i j b).restrictScalars (X.O i)).baseChange (X.Ok i k')) ∧
        Formalism.MainNotions.IntegralHeckeForms.InclAt bkP.ex i j b (Formalism.MainNotions.IntegralHeckeForms.SgJ bkP.ex E i j b) k' Q ψ) := by
    intro j hj b n d hd A Q k' ψ' hψ ψ ε
    rw [Formalism.MainNotions.IntegralHeckeForms.SgJ, hE j hj b]
    refine partBAt_iff _ i j b k' Q ψ ε (eTh_isLatIn _ i j b _ ?_)
      (hQ j hj b k' Q ψ (fun P hP => (hψ.1 P hP).1) (Finset.disjoint_union_right.1 hψ.2.1).1)
    rw [← ATheta_eq, ← jointSpan_eq]; exact hd.1
  constructor
  · intro h
    refine ⟨fun hs => ?_, fun hs eps' he _ S _ A => ?_⟩
    · obtain ⟨n, d, hd, -⟩ := h hs
      exact ⟨fun j b => Finset.univ.image (d j b), fun j hj b =>
        basisOf_of_isBasisSeries _ i j b E (hE j hj b) _ (hd j hj b)⟩
    · obtain ⟨n, d, hd, H⟩ := h hs
      obtain ⟨Q, k', ψ', e, h1, -, h2, h3, h4, h5⟩ := H eps' he (Formalism.MainNotions.IntegralHeckeForms.levs bkP.ex i S ∪ A)
      refine ⟨Q, k', ψ', h1, h2, e, h3, h4, fun a ha => ?_⟩
      obtain ⟨-, g2, g3, g4⟩ := h5 a ha
      exact ⟨fun j hj b => (key j hj b _ (hd j hj b) h1 _ _).1 (g3 j hj b), g2, g4⟩
  · rintro ⟨h1, h2⟩ hs
    obtain ⟨S, hS⟩ := h1 hs
    have hd := fun j hj b => isBasisSeries_of_basisOf _ i j b E (hE j hj b) (S j b) (hS j hj b).1 (hS j hj b).2
    refine ⟨fun j b => (S j b).card, fun j b a => (S j b).equivFin.symm a, hd, fun eps' he A => ?_⟩
    obtain ⟨Q, k', ψ', g1, g2, e, g3, g4, g5⟩ :=
      h2 hs eps' he (fun j hj b => (hS j hj b).1) S (fun j hj b => (hS j hj b).2) A
    obtain ⟨g0, g1'⟩ := (psiOk_union_iff _ _ _ _ _).1 g1
    refine ⟨Q, k', ψ', e, g0, fun j hj b a => (disjoint_levs_iff _ i S Q).1 g1' j hj b _
      ((S j b).equivFin.symm a).2, g2, g3, g4, fun a ha => ?_⟩
    obtain ⟨f1, f2, f3⟩ := g5 a ha
    exact ⟨partA_of_partAT bkP f2, f2, fun j hj b => (key j hj b _ (hd j hj b) g0 _ _).2 (f1 j hj b), f3⟩
end GlobalTheory.ExportCompare
