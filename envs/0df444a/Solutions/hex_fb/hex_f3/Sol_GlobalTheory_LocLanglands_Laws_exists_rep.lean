-- Prove2me | solution 1 for GlobalTheory.LocLanglands.Laws.exists_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:40:06.338631+00:00
-- url     : https://prove2.me/submissions/d04ed29c-8f33-42a7-b0d6-23d5afaa219c

import Mathlib
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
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
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LocLanglands
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {a : Weil h →* (w.adicCompletion E)ˣ}
variable {ha : IsLocalArtin h a} {ε : EpsFamily A} {rc : IrrGL (w.adicCompletion E) → WD h}
namespace GlobalTheory.LocLanglands
namespace Laws
theorem _root_.solution (H : Laws a ha ε rc) (y : WD h) :
    ∃ π : IrrRep (GL (Fin y.lpDim) (w.adicCompletion E)), rc (cls π) = y := by
  obtain ⟨⟨n, c⟩, rfl⟩ := H.bij.2 y
  have key : ∀ m, m = n → ∃ π : IrrRep (GL (Fin m) (w.adicCompletion E)), rc (cls π) = rc ⟨n, c⟩ := by
    rintro _ rfl
    exact ⟨c.rep, congrArg rc (congrArg (Sigma.mk _) c.cl_rep)⟩
  exact key _ (H.dim _)
end Laws
end GlobalTheory.LocLanglands
