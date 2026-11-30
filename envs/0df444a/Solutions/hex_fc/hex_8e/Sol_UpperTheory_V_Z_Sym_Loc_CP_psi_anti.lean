-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.CP.psi_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:30:27.347719+00:00
-- url     : https://prove2.me/submissions/1204092c-a400-4981-8dc8-e8afd49d4b44

import Definitions.hex_1f.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_ExistsFrame
import Definitions.hex_90.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IsFixMapIff
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_e3.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_ExistsPsi
import Theorems.hex_6c.hex_7d.Thm_UpperTheory_V_Z_Sym_Loc_CP_Bf_apply
import Theorems.hex_b7.hex_a1.Thm_UpperTheory_V_Z_Sym_Loc_CP_psi_apply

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
theorem _root_.solution {c t s ε : K} {β : Etau K τ} (hc : c = (τ ^ 2 - 4) * ε * s ^ 2) (hβ : QuadraticAlgebra.norm β * ε * s ^ 2 = 2 * t)
    (v w : K × Etau K τ) (y : Etau K τ) : ε • (psi s β v (psi s β w y) + psi s β w (psi s β v y)) = (2 * Bf τ c t v w) • y := by
  subst hc
  rw [QuadraticAlgebra.norm_def] at hβ
  ext <;> simp [psi_apply, Bf_apply, QuadraticAlgebra.trace_def]
  · linear_combination (2 * v.2.re * w.2.re + τ * v.2.re * w.2.im + 2 * v.2.im * w.2.im + τ * v.2.im * w.2.re) * y.re * hβ
  · linear_combination (2 * v.2.re * w.2.re + τ * v.2.re * w.2.im + 2 * v.2.im * w.2.im + τ * v.2.im * w.2.re) * y.im * hβ
end UpperTheory.V.Z.Sym.Loc.CP
