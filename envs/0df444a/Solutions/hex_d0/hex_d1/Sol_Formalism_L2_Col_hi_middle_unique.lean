-- Prove2me | solution 1 for Formalism.L2.Col.hi_middle_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:50:00.16043+00:00
-- url     : https://prove2.me/submissions/516b3c81-fa5e-492d-997c-bd9a55909e9e

import Definitions.hex_63.hex_18.Def_Formalism_LocalToGlobal_Columns_HeckeInertSq
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Theorems.hex_4c.hex_5c.Thm_Formalism_L2_Col_HiRel_of_ideal
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_f2.hex_00.Thm_Formalism_L2_Col_hi_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
theorem _root_.solution {I J : Ideal (𝓞 E)} (hIJ : I ⊔ J = ⊤) {Rx Ry : Submodule (𝓞 E) (Sp E n) →
    Submodule (𝓞 E) (Sp E n) → Prop} (hx : HiBd I Rx) (hy : HiBd J Ry) {d e₁ e₂ f : DecoSet E n ST SG}
    (h1 : Rx d.1.N e₁.1.N) (h1' : Ry e₁.1.N f.1.N) (h2 : Rx d.1.N e₂.1.N) (h2' : Ry e₂.1.N f.1.N)
    (hf1 : e₁.1.f = d.1.f) (hb1 : e₁.1.be = d.1.be) (hf2 : e₂.1.f = d.1.f) (hb2 : e₂.1.be = d.1.be) :
    e₁ = e₂ := by
  obtain ⟨α, hα, β, hβ, hab⟩ : ∃ α ∈ I, ∃ β ∈ J, α + β = 1 := by
    obtain ⟨a, ha, b, hb, h⟩ :=
      Submodule.mem_sup.1 (show (1 : 𝓞 E) ∈ I ⊔ J by rw [hIJ]; exact Submodule.mem_top)
    exact ⟨a, ha, b, hb, h⟩
  have r1 : HiRel α e₁.1.N d.1.N := HiRel.of_ideal (hx _ _ h1).2 (hx _ _ h1).1 hα
  have s1 : HiRel β e₁.1.N f.1.N := HiRel.of_ideal (hy _ _ h1').1 (hy _ _ h1').2 hβ
  have r2 : HiRel α e₂.1.N d.1.N := HiRel.of_ideal (hx _ _ h2).2 (hx _ _ h2).1 hα
  have s2 : HiRel β e₂.1.N f.1.N := HiRel.of_ideal (hy _ _ h2').1 (hy _ _ h2').2 hβ
  have hN : e₁.1.N = e₂.1.N := hi_eq hab r1 s1 r2 s2
  exact Subtype.ext (Deco.ext hN (hf1.trans hf2.symm) (hb1.trans hb2.symm))
end Formalism.L2.Col
