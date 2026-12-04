-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LinearODE.finiteDimensional_solSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:19:42.265776+00:00
-- url     : https://prove2.me/submissions/61ddec6a-f699-4c27-928d-1d50825e496c

import Mathlib
import Definitions.hex_4f.hex_79.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_CuspInvariantsFinite_CuspInvFin
import Definitions.hex_43.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearOdeValueDeterminedByShifts
import Theorems.hex_b7.hex_80.Thm_GlobalTheory_CompanionTheory_LinearODE_eq_zero_of_initial
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_AutMult_Contains_of_injective
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LinearODE
namespace GlobalTheory.CompanionTheory.LinearODE
theorem _root_.solution {p : Polynomial ℂ} (hp : p.Monic) :
    FiniteDimensional ℂ (solSpace p) := by
  let Φ : solSpace p →ₗ[ℂ] (Fin p.natDegree → ℂ) :=
    { toFun := fun F i => (F : ℕ → ℝ → ℂ) i 0
      map_add' := fun F G => rfl
      map_smul' := fun c F => rfl }
  refine Module.Finite.of_injective Φ ((injective_iff_map_eq_zero Φ).2 fun F hF => ?_)
  obtain ⟨hFd, hFr⟩ := F.2
  have hz := eq_zero_of_initial hp hFd hFr (fun k hk => congrFun hF ⟨k, hk⟩)
  exact Subtype.ext (funext hz)
end GlobalTheory.CompanionTheory.LinearODE
