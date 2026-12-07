-- Prove2me | solution 1 for UpperTheory.V.GradeZeroInterpolatingElement.flagL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:04:24.080989+00:00
-- url     : https://prove2.me/submissions/c1e0f89e-5914-459c-9daa-6e4295192932

import Definitions.hex_6e.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LocDefs
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_3a.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SplAdjUnit
import Definitions.hex_bd.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_FlagL
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_47.hex_05.Thm_UpperTheory_V_Loc_spPtL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
namespace UpperTheory.V.GradeZeroInterpolatingElement
theorem _root_.solution :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → ∀ r, D.EPt r → ∃ κ : Fin 4 → D.Gp l →* (PadicAlgCl l)ˣ, Af.IsFlagOn r.toHomUnits (D.Gp l) κ ∧ (∀ i (s : D.Gp l), (s : G ℚ Ω) ∈ D.Ip l → (κ i s : PadicAlgCl l) = ((D.ps i s : c.O) : PadicAlgCl l)) ∧ ∀ i (g : D.Gp l), ‖(κ i g : PadicAlgCl l) - ((D.ps i g : c.O) : PadicAlgCl l)‖ < 1 := by
  intro Ω _ _ _ l _ c D hD r hr
  obtain ⟨R, i1, i2, i3, ρ, y, hpt, rfl⟩ := hr
  obtain ⟨h, κ, hF, h1, h2, -⟩ := UpperTheory.V.Loc.spPtL D hD
    ((mapRep (y : R →+* PadicAlgCl l) ρ.hom).comp (D.Gp l).subtype)
    ⟨R, i1, i2, i3, D.loc ρ l, y, hpt.atL, rfl⟩
  refine ⟨κ, ⟨h⁻¹, fun s => ?_⟩, h1, h2⟩
  rw [inv_inv]
  exact hF s
end UpperTheory.V.GradeZeroInterpolatingElement
