-- Prove2me | solution 1 for UpperTheory.GalN.spl_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:53:53.274273+00:00
-- url     : https://prove2.me/submissions/b6e08764-4ee9-4fc7-9cdd-239b19cf5dff

import Definitions.hex_53.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_WeightsConj
import Definitions.hex_45.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AdmissibleTemperedUnramified
import Definitions.hex_d1.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_CuspAOfAb
import Theorems.hex_8b.hex_c4.Thm_UpperTheory_GalN_Aw_dim
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_db.hex_4f.Thm_UpperTheory_GalN_RelA_sum
import Theorems.hex_74.hex_24.Thm_UpperTheory_GalN_RelW_sum
import Theorems.hex_07.hex_94.Thm_UpperTheory_Lit_Car_RelA_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N
open GlobalTheory GlobalTheory.WeilDeligne UpperTheory.Lit.Car
open UpperTheory UpperTheory.GalN
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
namespace UpperTheory.GalN
theorem _root_.solution (T : GlobalTheory.RowTie.WDTie N A) {w : PlE H} (c : G H.E N.Om → ℂ) (t : ℕ) (y : A.LP w) :
    Spl N A c t y ↔ SplW c t (T.e w y) := by
  constructor
  · rintro ⟨a, b, e, d, m, p⟩
    exact ⟨T.e w a, T.e w b, by rw [e, T.sum], by rw [T.dim, d], (T.mono0 w b).1 m,
      fun σ hσ => by rw [← T.inePol w b σ hσ, p σ hσ]⟩
  · rintro ⟨a, b, e, d, m, p⟩
    obtain ⟨a, rfl⟩ := (T.e w).surjective a
    obtain ⟨b, rfl⟩ := (T.e w).surjective b
    exact ⟨a, b, (T.e w).injective (by rw [e, T.sum]), by rw [← T.dim, d], (T.mono0 w b).2 m,
      fun σ hσ => by rw [T.inePol w b σ hσ, p σ hσ]⟩
end UpperTheory.GalN
