-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PS.fg_ml
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:23:35.656936+00:00
-- url     : https://prove2.me/submissions/5321fddc-cd37-452e-8dbb-74353e325e38

import Definitions.hex_4c.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_Fv
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PS
open QuadraticAlgebra
variable {O : Type} [CommRing O] {K : Type} [Field K] [Algebra O K] {τ : K}
namespace UpperTheory.V.Z.Sym.Loc.PS
theorem _root_.solution {S : Set (Etau K τ)} (h : ∃ s : Finset (Etau K τ), S = Submodule.span O (s : Set (Etau K τ)))
    (z : (Etau K τ)ˣ) : ∃ s : Finset (Etau K τ), ml z S = Submodule.span O (s : Set (Etau K τ)) := by
  classical
  obtain ⟨s, rfl⟩ := h
  refine ⟨s.image ((z : Etau K τ) * ·), ?_⟩
  have e : ((z : Etau K τ) * ·) = ⇑(LinearMap.mulLeft O (z : Etau K τ)) := rfl
  rw [Finset.coe_image, e, ← Submodule.map_span, Submodule.map_coe]
  rfl
end UpperTheory.V.Z.Sym.Loc.PS
