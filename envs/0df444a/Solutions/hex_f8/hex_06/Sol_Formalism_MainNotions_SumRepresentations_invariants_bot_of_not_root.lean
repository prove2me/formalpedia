-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.invariants_bot_of_not_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T10:13:51.311484+00:00
-- url     : https://prove2.me/submissions/e5efb74a-4e1f-41ec-a400-2bc1f1aa6a2c

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_ea.hex_de.Thm_Formalism_MainNotions_SumRepresentations_twisted_character_at_frobenius
import Theorems.hex_5c.hex_2b.Thm_Formalism_IrreducibleCountingLemmas_Z_twist_invertible_holds
import Theorems.hex_15.hex_9b.Thm_ReciprocityTheory_Gal_Ine_le_Dec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
namespace Formalism.MainNotions.SumRepresentations
theorem _root_.solution (rb : G H.E N.Om →* GL (Fin R.r) (IsLocalRing.ResidueField (N.O i))) (w : PlE H)
    (hw : w ∉ placesOver H.E (N.l i))
    (hnr : ¬ (((rb (N.gam0 i w) : GL _ _) : Matrix (Fin R.r) (Fin R.r) _).charpoly).IsRoot
      (IsLocalRing.residue (N.O i) (chi1 N i (N.gam0 i w)))) (e : ℤ) :
    H0 ((Formalism.MainNotions.N.twistRep (Formalism.MainNotions.N.glRep rb) (At.chiEpsBar N i e)).comp
      (Dec (F := H.E) (N.plOm.1 w)).subtype) = ⊥ := by
  have hc0 : IsLocalRing.residue (N.O i) (chi1 N i (N.gam0 i w)) ≠ 0 :=
    ((Units.isUnit (N.chi i 1 (N.gam0 i w))).map (IsLocalRing.residue (N.O i))).ne_zero
  have hne : ¬ Module.End.HasEigenvalue (Matrix.toLin' ((rb (N.gam0 i w) : GL _ _) :
      Matrix (Fin R.r) (Fin R.r) (IsLocalRing.ResidueField (N.O i))) :
        Module.End (IsLocalRing.ResidueField (N.O i)) (Fin R.r → IsLocalRing.ResidueField (N.O i)))
      (IsLocalRing.residue (N.O i) (chi1 N i (N.gam0 i w))) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact hnr
  have hb := Formalism.IrreducibleCountingLemmas.Z.twist_invertible_holds _ _ _ _ hc0 hne
  rw [eq_bot_iff]
  intro v hv
  have h := hv ⟨N.gam0 i w, Ine_le_Dec _ (N.locNd_chebotarevPlace_mem i w)⟩
  have h2 : ((At.chiEpsBar N i e (N.gam0 i w) : (IsLocalRing.ResidueField (N.O i))ˣ) :
      IsLocalRing.ResidueField (N.O i)) • Matrix.toLin' ((rb (N.gam0 i w) : GL _ _) :
      Matrix (Fin R.r) (Fin R.r) (IsLocalRing.ResidueField (N.O i))) v = v := h
  rw [twisted_character_at_frobenius N w hw e] at h2
  rw [Submodule.mem_bot]
  apply hb.1
  show _ - v = _ - 0
  rw [h2, map_zero, smul_zero, sub_self, sub_self]
end Formalism.MainNotions.SumRepresentations
