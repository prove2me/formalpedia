-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.Wedge.eq_zero_of_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:51:06.626839+00:00
-- url     : https://prove2.me/submissions/6bf5e341-934b-499f-beef-b6aa3661a0d5

import Mathlib
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_f8.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionLoweringDerivationFormula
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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC GlobalTheory.CompanionTheory.HopfC.Wedge
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
namespace GlobalTheory.CompanionTheory.HopfC.Wedge
theorem _root_.solution {g : ℕ} (b : Module.Basis (Fin g) R V) (t : ⋀[R]^2 V)
    (h : ∀ l l', form l l' t = 0) : t = 0 := by
  refine (b.exteriorPower 2).forall_coord_eq_zero_iff.mp fun s => ?_
  rw [Module.Basis.coord_apply, exteriorPower.basis_repr_apply]
  have hv : (b.coord ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm s)) =
      ![b.coord (Set.powersetCard.ofFinEmbEquiv.symm s 0),
        b.coord (Set.powersetCard.ofFinEmbEquiv.symm s 1)] := by
    funext i
    fin_cases i <;> first | rfl | simp
  have key : exteriorPower.ιMultiDual R 2 b s =
      GlobalTheory.CompanionTheory.HopfC.Wedge.form (b.coord (Set.powersetCard.ofFinEmbEquiv.symm s 0))
        (b.coord (Set.powersetCard.ofFinEmbEquiv.symm s 1)) := by
    show exteriorPower.pairingDual R V 2
        (exteriorPower.ιMulti R 2 (b.coord ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm s))) = _
    rw [hv]
    rfl
  rw [key]
  exact h _ _
end GlobalTheory.CompanionTheory.HopfC.Wedge
