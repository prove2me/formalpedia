-- Prove2me | solution 1 for GlobalTheory.RowPar.exists_ss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:18:30.767498+00:00
-- url     : https://prove2.me/submissions/1e9b408a-db4a-4d3b-bd19-dd614aa47b89

import Mathlib
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_5d.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__TrivialOnInertiaOfUnr_d5f82434e8467b70
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Definitions.hex_1b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DenseFrobeniusSplitPlaces
import Definitions.hex_1b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsSemisimplificationOf
import Definitions.hex_7a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyEqOfSemisimplification
import Definitions.hex_ec.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsobaricDiscreteSelfDualMultOneOfIsobaricSumMult
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
import Definitions.hex_bd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceGoodSignature
import Definitions.hex_78.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FillPreservesIdempotent
import Theorems.hex_f0.hex_14.Thm_GlobalTheory_SemisimplificationCharpoly_charpoly_eq
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_91.hex_77.Thm_P2M_GlobalTheory_Proof_exists_semisimplification__exists_isSemisimplificationOf_b2e4cdd9bcc8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RowPar
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain Filter
namespace GlobalTheory.RowPar
theorem _root_.solution {Γ k : Type} [Group Γ] [Field k] {n : ℕ} (ρ : Γ →* GL (Fin n) k) :
    ∃ r : Γ →* GL (Fin n) k, IsSSRep r ∧ ρ.ker ≤ r.ker ∧
      ∀ g, (r g : Matrix (Fin n) (Fin n) k).charpoly = (ρ g : Matrix (Fin n) (Fin n) k).charpoly := by
  obtain ⟨s, hs⟩ := GlobalTheory.Proof.exists_semisimplification'.exists_isSemisimplificationOf (glRep (QuotientGroup.kerLift ρ))
  let t : (Γ ⧸ ρ.ker) →* GL (Fin n) k :=
    ((LinearMap.toMatrixAlgEquiv' (R := k) (n := Fin n)).toAlgHom.toMonoidHom.comp s).toHomUnits
  have ht : ∀ x, (t x : Matrix (Fin n) (Fin n) k) = LinearMap.toMatrix' (s x) := fun _ => rfl
  have hv : ∀ x v, (t x : Matrix (Fin n) (Fin n) k).mulVec v = s x v := fun x v => by
    rw [ht, LinearMap.toMatrix'_mulVec]
  refine ⟨t.comp (QuotientGroup.mk' _), fun W hW => ?_, fun g hg => ?_, fun g => ?_⟩
  · obtain ⟨W', h1, h2⟩ := hs.1 W fun x v hx => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
      rw [← hv]
      exact hW g v hx
    exact ⟨W', fun g v hx => (hv _ v).symm ▸ h1 (QuotientGroup.mk' _ g) v hx, h2⟩
  · rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).2 hg, map_one]
  · have h := GlobalTheory.SemisimplificationCharpoly.charpoly_eq _ _ hs (QuotientGroup.mk' _ g)
    rw [MonoidHom.comp_apply, ht, ← Matrix.charpoly_toLin', Matrix.toLin'_toMatrix', h]
    exact Matrix.charpoly_toLin' _
end GlobalTheory.RowPar
