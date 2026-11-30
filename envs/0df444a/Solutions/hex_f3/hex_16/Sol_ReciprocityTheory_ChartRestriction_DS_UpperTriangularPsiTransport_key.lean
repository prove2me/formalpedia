-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.UpperTriangularPsiTransport.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:48:55.950134+00:00
-- url     : https://prove2.me/submissions/f6a9c1d8-ccc3-40fa-ba18-3215b72e7346

import Definitions.hex_4b.hex_24.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaDensityMuCDtr
import Definitions.hex_03.hex_76.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaDensityUnique
import Theorems.hex_f0.hex_3c.Thm_ReciprocityTheory_ChartRestriction_DS_UpperTriangularPsiTransport_toM_emb
import Theorems.hex_db.hex_d0.Thm_ReciprocityTheory_ChartRestriction_DS_muPolar_isHaar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS.UpperTriangularPsiTransport
attribute [local instance] ReciprocityTheory.ChartRestriction.DS.UpperTriangularPsiTransport.instTGUpqT
attribute [local instance] ReciprocityTheory.ChartRestriction.DS.UpperTriangularPsiTransport.instBorelUpqT
namespace ReciprocityTheory.ChartRestriction.DS.UpperTriangularPsiTransport
theorem _root_.solution (cd : Formalism.BasicNotions.CDHaar) {P Q : ℕ} (e : Fin P ⊕ Fin Q ≃ Fin n) {ε : Fin n → Bool}
    (he1 : ∀ i, ε (e (Sum.inl i)) = true) (he2 : ∀ j, ε (e (Sum.inr j)) = false) :
    ∃ a : ENNReal, a ≠ ⊤ ∧ ∀ E : Set (Formalism.BasicNotions.UpqT P Q),
      cd.cd P Q E * ENNReal.ofReal (cPQ ε) = a * muCDtr e ε E := by
  have := cd.haar P Q
  have := muPolar_isHaar ε
  have : (Measure.map (psiC e he1 he2) (cd.cd P Q)).IsHaarMeasure :=
    ContinuousMulEquiv.isHaarMeasure_map (cd.cd P Q) (psiC e he1 he2)
  have hmap : Measure.map (psiM e he1 he2) (cd.cd P Q) = Measure.map (psiC e he1 he2) (cd.cd P Q) := rfl
  obtain ⟨s, hs⟩ : ∃ s : NNReal, Measure.map (psiC e he1 he2) (cd.cd P Q) = s • muPolar ε :=
    ⟨_, Measure.isMulLeftInvariant_eq_smul (Measure.map (psiC e he1 he2) (cd.cd P Q)) (muPolar ε)⟩
  refine ⟨(s : ENNReal), ENNReal.coe_ne_top, fun E => ?_⟩
  have hemb : MeasurableEmbedding (β := Fin n → Fin n → ℂ)
      (fun g : Formalism.BasicNotions.UpqT P Q => Matrix.reindex e e (Formalism.BasicNotions.UpqT.mat g)) :=
    (toM_emb ε).comp (psiM e he1 he2).measurableEmbedding
  have h1 : cd.cd P Q E = Measure.map (psiM e he1 he2) (cd.cd P Q) (psiM e he1 he2 '' E) := by
    rw [MeasurableEquiv.map_apply, Set.preimage_image_eq _ (psiM e he1 he2).injective]
  have h2 : muPolar ε (psiM e he1 he2 '' E) =
      muPolarMat ε ((fun g : Formalism.BasicNotions.UpqT P Q => Matrix.reindex e e (Formalism.BasicNotions.UpqT.mat g)) '' E) := by
    unfold muPolar
    rw [(toM_emb ε).comap_apply]
    exact congrArg (muPolarMat ε) (Set.image_image _ _ _)
  have h3 : muCDtr e ε E = ENNReal.ofReal (cPQ ε) *
      muPolarMat ε ((fun g : Formalism.BasicNotions.UpqT P Q => Matrix.reindex e e (Formalism.BasicNotions.UpqT.mat g)) '' E) := by
    unfold muCDtr
    rw [hemb.comap_apply, Measure.smul_apply, smul_eq_mul]
  rw [h1, hmap, hs, Measure.coe_nnreal_smul_apply, h2, h3]
  ring
end ReciprocityTheory.ChartRestriction.DS.UpperTriangularPsiTransport
