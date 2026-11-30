-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Hz.DiagPf.diag_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:47:44.32858+00:00
-- url     : https://prove2.me/submissions/3f5a7648-f2b6-47d9-ba2b-72ba74a096dc

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_f7.hex_e5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDiagPf
import Theorems.hex_ab.hex_a8.Thm_LateralTheory_CohomologicalPurity_Hz_DiagPf_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz LateralTheory.CohomologicalPurity.Hz.DiagPf
variable {A : Type} [CommRing A] (I : Ideal A)
variable {I}
namespace LateralTheory.CohomologicalPurity.Hz.DiagPf
theorem _root_.solution (hC : LeafComp) (hS : LeafSup) (hQ : LeafCoeq) (A : Type) [CommRing A] (I : Ideal A) :
    Nonempty (Diag A I) := by
  have hf : IsFiltered (Obj I) :=
    { cocone_objs := fun X Y => by
        obtain ⟨T, _, u, u', huu, hg⟩ := hS _ _ _ X.s Y.s I X.good Y.good
        obtain ⟨Z, ρ, hρ⟩ := key hC _ hg
        refine ⟨Z, ⟨ρ.comp u, by rw [RingHom.comp_assoc, hρ]⟩, ⟨ρ.comp u', ?_⟩, trivial⟩
        rw [RingHom.comp_assoc, ← huu, hρ]
      cocone_maps := fun X Y f g => by
        obtain ⟨T, _, w, hw, hg⟩ := hQ _ _ _ X.s Y.s I f.1 g.1 X.good Y.good f.2 g.2
        obtain ⟨Z, ρ, hρ⟩ := key hC _ hg
        refine ⟨Z, ⟨ρ.comp w, by rw [RingHom.comp_assoc, hρ]⟩, Subtype.ext ?_⟩
        change (ρ.comp w).comp f.1 = (ρ.comp w).comp g.1
        rw [RingHom.comp_assoc, RingHom.comp_assoc, hw]
      nonempty := by
        obtain ⟨Z, _, _⟩ := key hC (RingHom.id A) (hC.1 A A (RingEquiv.refl A) I)
        exact ⟨Z⟩ }
  refine ⟨@Diag.mk A _ I (Obj I) _ hf DF (fun X => X.s) (fun e => e.2) (fun X => X.good) ?_⟩
  intro j S _ ψ hψ
  have hg : Good (ψ.comp j.s) I := hC.2 _ _ _ _ _ _ j.good hψ
  obtain ⟨Z, ρ, hρ⟩ := key hC _ hg
  exact ⟨Z, ⟨ρ.comp ψ, hρ⟩, ρ, rfl⟩
end LateralTheory.CohomologicalPurity.Hz.DiagPf
