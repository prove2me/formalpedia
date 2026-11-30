-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.CP.mkL_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:49:54.239621+00:00
-- url     : https://prove2.me/submissions/be2565b8-c6f7-41da-b9c1-ad6c428173a5

import Definitions.hex_52.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_LatticeHomothetyOfEqUnimodular
import Definitions.hex_18.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_Descent
import Definitions.hex_c1.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_OmegaStar
import Theorems.hex_4a.hex_ac.Thm_UpperTheory_V_Z_Sym_Loc_CP_mkL_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.CP
open QuadraticAlgebra
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {Δ τ : K}
namespace UpperTheory.V.Z.Sym.Loc.CP
theorem _root_.solution {σ : K} (hσ : σ ≠ 0) {v w v' w' : K × Etau K τ} (h : mkL Δ σ (v, w) = mkL Δ σ (v', w')) : v = v' ∧ w = w' := by
  simp only [mkL_apply, Prod.mk.injEq, QuadraticAlgebra.mk.injEq, mul_right_inj' hσ] at h
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩ := h
  exact ⟨Prod.ext a (QuadraticAlgebra.ext c e), Prod.ext b (QuadraticAlgebra.ext d f)⟩
end UpperTheory.V.Z.Sym.Loc.CP
