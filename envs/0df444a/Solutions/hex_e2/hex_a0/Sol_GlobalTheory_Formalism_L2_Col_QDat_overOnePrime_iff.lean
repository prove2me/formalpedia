-- Prove2me | solution 1 for GlobalTheory.Formalism.L2.Col.QDat.overOnePrime_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:37:44.571981+00:00
-- url     : https://prove2.me/submissions/cad48b84-2437-4014-8204-4fa1c0b56bfe

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_eb.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OverOnePrimeOfCardLeOne
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open GlobalTheory GlobalTheory.Formalism GlobalTheory.Formalism.L2 GlobalTheory.Formalism.L2.Col
open _root_.Formalism.BasicNotions _root_.Formalism.L2.Host _root_.Formalism.L2.DIV _root_.Formalism.FrobeniusOrbits
namespace GlobalTheory.Formalism.L2.Col
namespace QDat
theorem _root_.solution {X : Fields} (Z : QDat X) (p : ℕ) :
    QDat.OverOnePrime Z p ↔ ∀ P ∈ Z.Q, ∀ P' ∈ Z.Q, ((p : ℕ) : 𝓞 X.E) ∈ P.asIdeal → ((p : ℕ) : 𝓞 X.E) ∈ P'.asIdeal →
      ∀ x : 𝓞 X.E, (x : X.E) ∈ X.Kq → x ∈ P.asIdeal → x ∈ P'.asIdeal := by
  constructor
  · intro h P hP P' hP' h1 h2 x hx hxP
    have hint : IsIntegral ℤ (⟨(x : X.E), hx⟩ : X.Kq) :=
      (isIntegral_algHom_iff X.Kq.subtype.toIntAlgHom Subtype.val_injective).1 (RingOfIntegers.isIntegral_coe x)
    obtain ⟨y, hy⟩ : ∃ y : 𝓞 X.Kq, RingOfIntegers.mapRingHom X.Kq.subtype y = x :=
      ⟨⟨⟨(x : X.E), hx⟩, hint⟩, RingOfIntegers.ext rfl⟩
    have h3 : y ∈ P.asIdeal.comap (RingOfIntegers.mapRingHom X.Kq.subtype) := by
      rw [Ideal.mem_comap, hy]
      exact hxP
    rw [h P hP P' hP' h1 h2, Ideal.mem_comap, hy] at h3
    exact h3
  · intro h P hP P' hP' h1 h2
    ext y
    rw [Ideal.mem_comap, Ideal.mem_comap]
    exact ⟨h P hP P' hP' h1 h2 _ (y : X.Kq).2, h P' hP' P hP h2 h1 _ (y : X.Kq).2⟩
end QDat
end GlobalTheory.Formalism.L2.Col
