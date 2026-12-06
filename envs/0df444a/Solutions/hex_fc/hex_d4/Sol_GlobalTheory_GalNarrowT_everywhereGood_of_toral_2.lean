-- Prove2me | solution 2 for GlobalTheory.GalNarrowT.everywhereGood_of_toral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T17:48:08.646575+00:00
-- url     : https://prove2.me/submissions/3693a60d-6360-41a5-8d5e-4d77310f4bde

import Mathlib
import Definitions.hex_b0.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedGaloisRepNarrow7
import Definitions.hex_04.hex_33.Def_CompanionTheory_EightfoldTheory_ZeroLevelTheory_LocalLanglands_Imports
import Definitions.hex_cd.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedGaloisRepNarrowT
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.GalNarrowT
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] {l : ℕ} [Fact l.Prime] {a : ℕ}
  [IsAlgClosure E Ω] [IsCMField E]
namespace GlobalTheory.GalNarrowT
theorem _root_.solution {π : CuspSub E a}
    (H : ∀ (w : HeightOneSpectrum (𝓞 E)) (σ : SmIrr (GL (Fin a) (w.adicCompletion E))), π.IsLocComp w σ →
      UpperTheory.Zero.LLC.Toral (IrrGL.of σ.ρ σ.smooth σ.irred)) : EverywhereGood π := by
  intro w σ hσ
  obtain ⟨s, hs, hy⟩ := H w σ hσ
  exact ⟨s, hs, fun y hy' => Or.inl (hy y hy')⟩
end GlobalTheory.GalNarrowT
