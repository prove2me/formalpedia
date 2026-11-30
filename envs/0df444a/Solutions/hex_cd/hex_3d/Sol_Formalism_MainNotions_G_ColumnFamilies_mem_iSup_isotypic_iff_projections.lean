-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.mem_iSup_isotypic_iff_projections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:04:59.870264+00:00
-- url     : https://prove2.me/submissions/b2252b5f-a80d-42f5-b643-3443a9e270b4

import Definitions.hex_d9.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LowerSetTypesSpan
import Definitions.hex_f9.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleWordBasis
import Definitions.hex_bd.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GeneratedWeightLemmaOfReducibility
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_c1.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ContravariantOrthogonalityHolds
import Definitions.hex_7c.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorSelfAdjoint
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints
variable {R : Type} [Field R] [CharZero R] {N : ℕ} (LL : Letters (Fin N)) {n : ℕ} (S : Set (Fin N))
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution {e : (Fin n → ℤ) → Module.End R (MvPolynomial (Fin N × Fin n) R)}
    (sys : DecSys (isoSub (glOps R n LL S)) e) (pi : Set (Fin n → ℤ)) (G : MvPolynomial (Fin N × Fin n) R) :
    G ∈ (⨆ lam ∈ pi, isoSub (glOps R n LL S) lam) ↔ ∀ mu, e mu G ≠ 0 → mu ∈ pi := by
  classical
  constructor
  · intro hG mu hne
    by_contra hmu
    apply hne
    have hle : (⨆ lam ∈ pi, isoSub (glOps R n LL S) lam) ≤ LinearMap.ker (e mu) := by
      refine iSup₂_le fun lam hlam => ?_
      intro x hx
      have : lam ≠ mu := fun h => hmu (h ▸ hlam)
      exact sys.zero_on mu lam this x hx
    exact hle hG
  · intro h
    obtain ⟨T, hT⟩ := sys.cover G
    rw [hT]
    refine Submodule.sum_mem _ fun mu _ => ?_
    by_cases h0 : e mu G = 0
    · rw [h0]; exact Submodule.zero_mem _
    · exact (le_iSup₂ (f := fun lam (_ : lam ∈ pi) => isoSub (glOps R n LL S) lam) mu (h mu h0)) (sys.mem mu G)
end Formalism.MainNotions.G.ColumnFamilies
