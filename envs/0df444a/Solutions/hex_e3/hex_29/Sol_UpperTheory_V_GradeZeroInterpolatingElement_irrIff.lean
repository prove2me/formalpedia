-- Prove2me | solution 1 for UpperTheory.V.GradeZeroInterpolatingElement.irrIff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:11:32.494277+00:00
-- url     : https://prove2.me/submissions/6e1616f7-5cd6-4919-9099-6f00b74490db

import Definitions.hex_6e.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LocDefs
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_8d.hex_8e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_Burnside
import Definitions.hex_1f.hex_78.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IrreducibleIffStable
import Definitions.hex_f1.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_IrrIff
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_6c.hex_8b.Thm_KStar_Schema_span_eq_top_of_irreducible
import Theorems.hex_9a.hex_e0.Thm_UpperTheory_Reformulated_B_StableSubmoduleBotOrTopOfSpanEqTop_irrIff_stable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
private theorem irrIff_stable {H K : Type} [Group H] [Field K] {n : ℕ} (r : H →* Matrix (Fin n) (Fin n) K)
    (h : Submodule.span K (Set.range r) = ⊤) (W : Submodule K (Fin n → K))
    (hW : ∀ g, ∀ v ∈ W, (r g).mulVec v ∈ W) : W = ⊥ ∨ W = ⊤ :=
  _root_.UpperTheory.Reformulated.B.StableSubmoduleBotOrTopOfSpanEqTop.irrIff_stable r h W hW
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
namespace UpperTheory.V.GradeZeroInterpolatingElement
theorem _root_.solution :
    ∀ {H : Type} [Group H] (K : Type) [Field K] [IsAlgClosed K], (∀ r : H →* M4 K, Irr r ↔ Af.IsIrr r.toHomUnits) ∧ ∀ r r' : H →* M4 K, IsConj4 r r' ↔ Af.RepIso r.toHomUnits r'.toHomUnits := by
  intro H _ K _ _
  refine ⟨fun r => ⟨fun h => ?_, fun h => ?_⟩, fun r r' => ⟨?_, ?_⟩⟩
  · exact ⟨top_ne_bot, fun _ _ _ => Submodule.mem_top, fun W _ hW => irrIff_stable r h W hW⟩
  · exact KStar.Schema.span_eq_top_of_irreducible r fun N hN => h.2.2 N le_top hN
  · rintro ⟨u, hu⟩
    exact ⟨u, fun s => Units.ext (hu s)⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, fun s => congrArg Units.val (hu s)⟩
end UpperTheory.V.GradeZeroInterpolatingElement
