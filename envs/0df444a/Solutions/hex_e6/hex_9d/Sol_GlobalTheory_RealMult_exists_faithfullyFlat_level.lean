-- Prove2me | solution 1 for GlobalTheory.RealMult.exists_faithfullyFlat_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:06:20.989093+00:00
-- url     : https://prove2.me/submissions/1b740c81-5342-4e7b-8cb2-483d91bc6f8d

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_79.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFaithfullyFlatLevelOf
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFreeRankTwo
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatCoverWithLevel
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_cc.hex_30.Thm_GlobalTheory_RealMult_exists_faithfullyFlat_level_of
import Theorems.hex_bc.hex_3f.Thm_GlobalTheory_RealMult_torsion_free_rank_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.RealMult
theorem _root_.solution :
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (𝔠 : FracId F) (N : ℕ), 1 ≤ N →
      ∀ (R : Type) [CommRing R], IsUnit (N : R) → ∀ X : Obj F 𝔠 (Sp R),
        ∃ (R' : Type) (_ : CommRing R') (σ : R →+* R') (X' : Obj F 𝔠 (Sp R')) (φ : X'.A.left ⟶ X.A.left),
          σ.FaithfullyFlat ∧ X'.IsPullBy X (spMap σ) φ ∧ Nonempty (X'.Level N) :=
  GlobalTheory.RealMult.exists_faithfullyFlat_level_of GlobalTheory.RealMult.torsion_free_rank_two
end GlobalTheory.RealMult
