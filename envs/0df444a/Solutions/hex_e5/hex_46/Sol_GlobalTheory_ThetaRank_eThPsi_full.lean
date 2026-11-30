-- Prove2me | solution 1 for GlobalTheory.ThetaRank.eThPsi_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:35:39.555294+00:00
-- url     : https://prove2.me/submissions/dd9d61c3-f5cf-4f48-ba68-7681a7e0cd0c

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ThetaSeriesDatumMemLevelTypeForms
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexRationalTmulCoord
import Theorems.hex_04.hex_ec.Thm_GlobalTheory_ThetaRank_map_allK
import Theorems.hex_b4.hex_1d.Thm_GlobalTheory_ThetaRank_exists_smul_mem_cut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaRank
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.IntegralHeckeForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
namespace GlobalTheory.ThetaRank
theorem _root_.solution (i : X.Tw) (j : ℕ) (b : Bool) (k : ℕ) (Q : Finset (PlE D.host))
    (ψ : G D.host.E N.Om →* (X.Ok i k)ˣ) (C : ClassAt Y i j b k Q ψ) (Z : CxAt Y i j b k Q ψ)
    (h0 : C.ClassSum (Y.MtLat i j b k Q ψ) (Y.thP i j b k Q ψ)) (h1 : Z.OrthSum (allK Y i j b k))
    (h2 : Z.PosScalar (Y.thP i j b k Q ψ)) (h3 : Z.GoodProj (allK Y i j b k) (eK Y i j b k))
    (Sg : Set (Y.Dat i j b)) (hT : C.thetaReps ≤ ThPsi Y i j b k Q ψ Sg)
    (hP : ∀ a ∈ Sg, Y.thPsi i j b k Q ψ a ⊆ (allK Y i j b k : Set (X.Ok i k ⊗[X.O i] Y.Fm i j b))) :
    eThPsi Y i j b k Q ψ Sg ≤ ((V0 Y i j b).restrictScalars (X.O i)).baseChange (X.Ok i k) ∧
      ∀ x ∈ ((V0 Y i j b).restrictScalars (X.O i)).baseChange (X.Ok i k),
        ∃ c : X.Ok i k, c ≠ 0 ∧ c • x ∈ eThPsi Y i j b k Q ψ Sg := by
  refine ⟨?_, exists_smul_mem_cut Y i j b k Q ψ C Z h0 h1 h2 h3 _ hT⟩
  rw [← map_allK]
  exact Submodule.map_mono (Submodule.span_le.2 (Set.iUnion₂_subset hP))
end GlobalTheory.ThetaRank
