-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NerveNorm.exists_stutter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:51:46.286161+00:00
-- url     : https://prove2.me/submissions/240fdf86-d0f3-4b28-b332-c10b749203cf

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_8f.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChainHomotopyFiniteProjector
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open AlgebraicTopology AlgebraicTopology.DoldKan Simplicial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NerveNorm
variable {R : Type} [CommRing R] {P : Type} [PartialOrder P]
namespace GlobalTheory.CompanionTheory.NerveNorm
theorem _root_.solution [Finite P] (n : ℕ) (hn : Nat.card P < n + 1) (c : Fin (n + 2) ⥤ Pᵒᵖ) :
    ∃ i : Fin (n + 1), c.obj i.castSucc = c.obj i.succ := by
  by_contra hne
  simp only [not_exists] at hne
  have hanti : StrictAnti fun k : Fin (n + 2) => (c.obj k).unop := by
    rw [Fin.strictAnti_iff_succ_lt]
    intro i
    have hle : (c.obj i.succ).unop ≤ (c.obj i.castSucc).unop :=
      leOfHom (c.map (homOfLE (show i.castSucc < i.succ from Fin.castSucc_lt_succ).le)).unop
    exact lt_of_le_of_ne hle fun heq => hne i (Opposite.unop_injective heq).symm
  haveI := Fintype.ofFinite P
  have hcard := Fintype.card_le_of_injective _ hanti.injective
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at hcard
  omega
end GlobalTheory.CompanionTheory.NerveNorm
