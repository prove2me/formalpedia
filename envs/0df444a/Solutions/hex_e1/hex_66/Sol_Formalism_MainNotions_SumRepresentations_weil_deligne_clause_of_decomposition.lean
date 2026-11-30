-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.weil_deligne_clause_of_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:05:54.447333+00:00
-- url     : https://prove2.me/submissions/94b95982-880f-4582-860c-ac1428c0431f

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_f9.hex_f5.Thm_Formalism_MainNotions_SumRepresentations_weil_deligne_clause_of_split
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
  (r : N.X i → (G H.E N.Om →* GL (Fin R.nV) (N.O i)))
namespace Formalism.MainNotions.SumRepresentations
theorem _root_.solution (A : NAut N) (hT : At.TieGal N A) (hG1 : At.G1 N i r) (w : PlE H)
    (hw : w ∉ placesOver H.E (N.l i))
    (hcont : ∀ x, At.ContQ N i (mapRep (iotaOQ N A i) (r x)))
    (hwd : ∀ x, ∃ p q : A.LP w, A.wdOf i (mapRep (iotaOQ N A i) (r x)) w = A.lpSum p q ∧ A.lpDim q = R.t ∧
      A.mono0 q ∧ ∀ σ ∈ Ine (F := H.E) (N.plOm.1 w),
        A.inePol q σ = (X - C (iotaO N A i (chi1 N i σ))) ^ R.t)
    (hmult : ∀ x, (((redRep N i (r x) (N.gam0 i w) : GL _ _) :
        Matrix (Fin R.nV) (Fin R.nV) (IsLocalRing.ResidueField (N.O i))).charpoly).rootMultiplicity
      (IsLocalRing.residue (N.O i) (chi1 N i (N.gam0 i w))) = R.t) :
    ∃ Pp : Polynomial (N.T i),
      IsUnit (Pp.eval (algebraMap (N.O i) (N.T i) (chi1 N i (N.gam0 i w)))) ∧
      ∀ x, ∀ γ ∈ Ine (F := H.E) (N.plOm.1 w),
        Polynomial.aeval ((r x (N.gam0 i w) : GL _ _) : Matrix (Fin R.nV) (Fin R.nV) (N.O i))
            (Pp.map ((Pi.evalRingHom (fun _ : N.X i => N.O i) x).comp (N.T i).val.toRingHom)) *
          (((r x γ : GL _ _) : Matrix (Fin R.nV) (Fin R.nV) (N.O i)) - chi1 N i γ • 1) = 0 := by
  refine weil_deligne_clause_of_split N r hG1 w (iotaOQ N A i)
    ((A.iotaQ i).injective.comp (IsFractionRing.injective (N.O i) (FractionRing (N.O i)))) (fun x => ?_) hmult
  obtain ⟨p, q, h1, h2, h3, h4⟩ := hwd x
  obtain ⟨U, U', hc, -, hU', hst, hsc⟩ := (hT.2.2.2 i).1 R.nV _ (hcont x) w hw p q h1
  refine ⟨U, U', hc, hU'.trans h2, fun γ hγ => ⟨(hst γ hγ).1, ?_⟩⟩
  refine hsc h3 γ hγ (iotaOQ N A i (chi1 N i γ)) ?_
  rw [h2, h4 γ hγ]
  rfl
end Formalism.MainNotions.SumRepresentations
