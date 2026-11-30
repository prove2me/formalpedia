-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.weil_deligne_clause_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T10:13:57.781504+00:00
-- url     : https://prove2.me/submissions/c84f9d90-6460-46d7-918f-09faf882d12c

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_30.hex_4d.Thm_P2M_Formalism_MainNotions_SumRepresentations_toLinAlgEquiv__eq_dfeba4d1f898
import Theorems.hex_4a.hex_47.Thm_Formalism_MainNotions_SumRepresentations_kill_descend
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_86.hex_72.Thm_Formalism_IrreducibleCountingLemmas_Z_fifth_assembly_second
import Theorems.hex_0e.hex_e4.Thm_Formalism_IrreducibleCountingLemmas_Z_first_charpoly_in_T
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key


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
theorem _root_.solution (hG1 : At.G1 N i r) (w : PlE H) {K : Type} [Field K] (f : N.O i →+* K)
    (hf : Function.Injective f)
    (hdec : ∀ x, ∃ U U' : Submodule K (Fin R.nV → K), IsCompl U U' ∧ Module.finrank K U' = R.t ∧
      ∀ γ ∈ Ine (F := H.E) (N.plOm.1 w),
        (∀ v ∈ U, ((mapRep f (r x) γ : GL _ _) : Matrix (Fin R.nV) (Fin R.nV) K).mulVec v ∈ U) ∧
        (∀ v ∈ U', ((mapRep f (r x) γ : GL _ _) : Matrix (Fin R.nV) (Fin R.nV) K).mulVec v =
          f (chi1 N i γ) • v))
    (hmult : ∀ x, (((redRep N i (r x) (N.gam0 i w) : GL _ _) :
        Matrix (Fin R.nV) (Fin R.nV) (IsLocalRing.ResidueField (N.O i))).charpoly).rootMultiplicity
      (IsLocalRing.residue (N.O i) (chi1 N i (N.gam0 i w))) = R.t) :
    ∃ Pp : Polynomial (N.T i),
      IsUnit (Pp.eval (algebraMap (N.O i) (N.T i) (chi1 N i (N.gam0 i w)))) ∧
      ∀ x, ∀ γ ∈ Ine (F := H.E) (N.plOm.1 w),
        Polynomial.aeval ((r x (N.gam0 i w) : GL _ _) : Matrix (Fin R.nV) (Fin R.nV) (N.O i))
            (Pp.map ((Pi.evalRingHom (fun _ : N.X i => N.O i) x).comp (N.T i).val.toRingHom)) *
          (((r x γ : GL _ _) : Matrix (Fin R.nV) (Fin R.nV) (N.O i)) - chi1 N i γ • 1) = 0 := by
  let _ : Algebra (N.O i) K := f.toAlgebra
  obtain ⟨F, -, hF⟩ := Formalism.IrreducibleCountingLemmas.Z.first_charpoly_in_T (N.O i) (N.X i) (N.T i) R.nV
    (fun x => ((r x (N.gam0 i w) : GL _ _) : Matrix (Fin R.nV) (Fin R.nV) (N.O i)))
    (fun j => by
      obtain ⟨g, hg⟩ := hG1 (N.gam0 i w) j
      have : (fun x => (Matrix.charpolyRev ((r x (N.gam0 i w) : GL (Fin R.nV) (N.O i)) :
          Matrix (Fin R.nV) (Fin R.nV) (N.O i))).coeff j) = (g : N.X i → N.O i) := by
        funext x
        exact (hg x).symm
      rw [this]
      exact g.2)
  choose U U' hc hfr hst using hdec
  have key : ∀ γ ∈ Ine (F := H.E) (N.plOm.1 w), ∃ P : Polynomial (N.T i), P.Monic ∧
      F = P * (X - C (algebraMap (N.O i) (N.T i) (chi1 N i (N.gam0 i w)))) ^ R.t ∧
      IsUnit (P.eval (algebraMap (N.O i) (N.T i) (chi1 N i (N.gam0 i w)))) ∧
      ∀ x, (aeval (Matrix.toLinAlgEquiv' (((r x (N.gam0 i w) : GL _ _) :
          Matrix (Fin R.nV) (Fin R.nV) (N.O i)).map f) : Module.End K (Fin R.nV → K))
          ((P.map (Formalism.IrreducibleCountingLemmas.Z.ev (N.T i) x)).map f)) *
        ((Matrix.toLinAlgEquiv' (((r x γ : GL _ _) : Matrix (Fin R.nV) (Fin R.nV) (N.O i)).map f) :
          Module.End K (Fin R.nV → K)) - algebraMap K (Module.End K (Fin R.nV → K)) (f (chi1 N i γ))) = 0 := by
    intro γ hγ
    exact Formalism.IrreducibleCountingLemmas.Z.fifth_assembly_second (N.O i) K hf (N.X i) (N.T i) (N.T_local i)
      (fun _ => Fin R.nV → K) U U'
      (fun x => Matrix.toLinAlgEquiv' (((r x (N.gam0 i w) : GL _ _) :
          Matrix (Fin R.nV) (Fin R.nV) (N.O i)).map f))
      (fun x => Matrix.toLinAlgEquiv' (((r x γ : GL _ _) : Matrix (Fin R.nV) (Fin R.nV) (N.O i)).map f))
      (chi1 N i (N.gam0 i w)) (chi1 N i γ) R.t F
      (fun x => by
        rw [hF x, toLinAlgEquiv'_eq, Matrix.charpoly_toLin', Matrix.charpoly_map]
        rfl)
      hc
      (fun x v hv => ((hst x _ (N.locNd_chebotarevPlace_mem i w)).1 v hv))
      (fun x v hv => ((hst x γ hγ).1 v hv))
      (fun x v hv => ((hst x _ (N.locNd_chebotarevPlace_mem i w)).2 v hv))
      (fun x v hv => ((hst x γ hγ).2 v hv))
      hfr
      (fun x => by
        rw [hF x, ← Matrix.charpoly_map]
        exact hmult x)
  obtain ⟨P0, -, hP0, hu0, -⟩ := key _ (N.locNd_chebotarevPlace_mem i w)
  refine ⟨P0, hu0, fun x γ hγ => ?_⟩
  obtain ⟨P, -, hP, -, hk⟩ := key γ hγ
  have hPP : P = P0 :=
    ((monic_X_sub_C (algebraMap (N.O i) (N.T i) (chi1 N i (N.gam0 i w)))).pow R.t).isRegular.right
      (hP.symm.trans hP0)
  subst hPP
  exact kill_descend f hf _ _ _ _ (hk x)
end Formalism.MainNotions.SumRepresentations
