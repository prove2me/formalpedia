-- Prove2me | solution 1 for GlobalTheory.AnPer.Charts.cochain_eq_ptHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:28:35.048875+00:00
-- url     : https://prove2.me/submissions/198eada2-3f63-4c5b-8c3c-688897dde29a

import Mathlib
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_8e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJetExtensionSquareZero
import Definitions.hex_95.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CochainEqOfSameDegreeChartMorphism
import Theorems.hex_b4.hex_f5.Thm_GlobalTheory_AnPer_Charts_cochain_fromTriv_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.CatCoh GlobalTheory.AnPer GlobalTheory.AnPer.Charts TopologicalSpace
open GlobalTheory GlobalTheory.AnPer GlobalTheory.AnPer.Charts
variable {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ}
namespace GlobalTheory.AnPer.Charts
theorem _root_.solution {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ}
    (K : Charts F) (h : C1 K.Oc) (l : Λ)
    (H : ∀ (k : K.K) (T : K.Obj) (χ : K.jet k ⟶ T), χ.deg = l → h _ _ (jet0 k ≫ χ) = h _ _ (jet1 k ≫ χ))
    (k : K.K) (T : K.Obj) (f : K.triv k ⟶ T) (hf : f.deg = l) :
    h _ _ f = h _ _ (ptHom T (Charts.Hom.le f)) := by
  subst hf
  letI := (K.triv k).alg
  exact cochain_fromTriv_eq K h f.deg H T (Charts.Hom.le f) f.φ.toRingHom (Charts.Hom.close f)
    (fun x ↦ f.φ.commutes x)
end GlobalTheory.AnPer.Charts
