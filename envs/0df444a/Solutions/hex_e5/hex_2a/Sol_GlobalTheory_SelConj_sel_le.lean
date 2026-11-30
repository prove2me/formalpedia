-- Prove2me | solution 1 for GlobalTheory.SelConj.sel_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:25:34.517683+00:00
-- url     : https://prove2.me/submissions/3fe3608c-2aaa-48d1-94ac-27726264d348

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_37.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelGLengthConj
import Theorems.hex_f6.hex_d7.Thm_GlobalTheory_SelConj_qMat_one
import Theorems.hex_98.hex_b8.Thm_GlobalTheory_SelConj_map_left_inv
import Theorems.hex_0a.hex_9e.Thm_GlobalTheory_SelConj_sel_map
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SelConj
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations ReciprocityTheory.Gal TensorProduct
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] (A : Formalism.GaloisCohomology.Places E Ω)
  (l : ℕ) [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (P : LocPrime l)
  (nb : ∀ w, w ∈ placesOver E l → LocBridge l E Ω (Dec (F := E) (A.1 w)) O)
  (Sig : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E))) {k : ℕ}
namespace GlobalTheory.SelConj
theorem _root_.solution (M M' : Formalism.ConjugateSelfDual.G E Ω →* Matrix (Fin k) (Fin k) O)
    (U U' : Matrix (Fin k) (Fin k) O) (hi : U' * U = 1)
    (h : ∀ g, M' g * U = U * M g) (h' : ∀ g, M g * U' = U' * M' g) :
    Module.length O (Br.selG A l P nb Sig M) ≤ Module.length O (Br.selG A l P nb Sig M') := by
  refine Module.length_le_of_injective
    ((mapH1 (WKG M) (WKG M') (qMat (FractionRing O) U) continuous_of_discreteTopology
      (qMat_equiv M M' U h)).restrict (sel_map A l P nb Sig M M' U h)) ?_
  intro x y hxy
  apply Subtype.ext
  have e := congrArg (fun z => mapH1 (WKG M') (WKG M) (qMat (FractionRing O) U')
    continuous_of_discreteTopology (qMat_equiv M' M U' h') (Subtype.val z)) hxy
  have hi' : ∀ m, qMat (FractionRing O) U' (qMat (FractionRing O) U m) = m := fun m => by
    rw [qMat_mul, hi, qMat_one]
  simpa only [LinearMap.restrict_apply, map_left_inv _ _ _ _ _ _ _ _ hi'] using e
end GlobalTheory.SelConj
