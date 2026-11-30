-- Prove2me | solution 1 for Formalism.L2.psi_mem_E_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:34:41.022017+00:00
-- url     : https://prove2.me/submissions/f7b0c87f-ad64-4044-bf3c-33d591c1461a

import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Definitions.hex_f4.hex_0d.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverLen
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Theorems.hex_c3.hex_d9.Thm_Formalism_L2_NCov_mem_E_iff
import Theorems.hex_1e.hex_1e.Thm_Formalism_L2_genAt_iff
import Theorems.hex_25.hex_84.Thm_Formalism_L2_mem_heckeEig_iff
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
open Formalism.BasicNotions Module Module.End
open Formalism Formalism.L2
variable {D : D7} {M : MtFam D}
namespace Formalism.L2
theorem _root_.solution (T : NormalizedLocalCompatibility D M) (hact : PsiAct T) {j : ℕ} {w : D.what₂.places.Pl} {i : D.nd.Loc}
    (h : i ∈ D.nd.locs j w) (x : D.nd.X i) (y : TensorProduct (D.nd.O i) (FractionRing (D.nd.O i)) (D.nd.Mt i)) :
    y ∈ heckeEig (D.nd.T i) (D.nd.act i) x ↔
      T.Psi j w i h y ∈ NCov.E (heckeAlg T.B j w) (T.ptX j w i h x).1 := by
  have hval : ∀ v k (hvk : GenAt D (D.what₂.places.resChar w) (T.B.Qc j w) v k),
      (T.phK j w i h).toRingHom
          (algebraMap (D.nd.O i) (FractionRing (D.nd.O i)) ((D.nd.hT i v k : D.nd.X i → D.nd.O i) x)) =
        NCov.pt (T.ptX j w i h x).1 ⟨T.B.hK j w v k, Algebra.subset_adjoin ⟨v, k, hvk, rfl⟩⟩ := by
    intro v k hvk
    exact (T.phK_alg j w i h _).trans (congrArg _ (T.ptX_hT j w i h x v k hvk))
  rw [mem_heckeEig_iff, NCov.mem_E_iff]
  constructor
  · rintro hy _ ⟨v, k, hvk, rfl⟩
    obtain ⟨hso, hk1, hk2⟩ := (genAt_iff T h v k).2 hvk
    have e := congrArg (T.Psi j w i h) (hy v k hso hk1 hk2)
    rw [hact j w i h v k hvk, LinearMap.map_smulₛₗ, hval v k hvk] at e
    exact e
  · intro hy v k hso hk1 hk2
    have hvk := (genAt_iff T h v k).1 ⟨hso, hk1, hk2⟩
    apply T.Psi_inj j w i h
    rw [hact j w i h v k hvk, LinearMap.map_smulₛₗ, hval v k hvk]
    exact hy _ ⟨v, k, hvk, rfl⟩
end Formalism.L2
