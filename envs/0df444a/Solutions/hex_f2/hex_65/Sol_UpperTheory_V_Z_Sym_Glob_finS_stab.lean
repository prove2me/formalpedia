-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.finS_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:33:36.786956+00:00
-- url     : https://prove2.me/submissions/c5a5e34d-ace3-4e8a-96d5-b18f20fef4e0

import Definitions.hex_31.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSLoc
import Definitions.hex_b4.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSStab
import Theorems.hex_ac.hex_5c.Thm_UpperTheory_V_Z_Sym_Glob_fin_SU
import Theorems.hex_20.hex_c1.Thm_UpperTheory_V_Z_Sym_Glob_int_conj
import Theorems.hex_1d.hex_e0.Thm_UpperTheory_V_Z_Sym_Glob_den_DA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix Loc
variable {F : Type} [Field F] [NumberField F]
variable {Δ : F}
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution (D : Dat Δ) (h : D.Ok) (hU : D.U2 ≤ (rpg _ _).box fun v : Pl F => KD (cv v Δ) (Ov v))
    {V : Type} [AddCommGroup V] [Module ℂ V] {ch : F → ℂ} {x : DA Δ} {B : Base (SU Δ) (SA Δ) V} (hB : D.IsBS ch x B)
    (g : SA Δ) : B.Γ₀.relIndex ((B.U.map (MulAut.conj g).toMonoidHom).comap B.ι) ≠ 0 := by
  have := h.real
  obtain ⟨n, hn, h1⟩ := den_DA ((g : DA Δ) * x)
  obtain ⟨n', hn', h2⟩ := den_DA ((g : DA Δ) * x)⁻¹
  rw [hB.Γ₀, Subgroup.relIndex_bot_left]
  refine Nat.card_ne_zero.2 ⟨inferInstance, ?_⟩
  refine ((fin_SU h.neg (n * n') (mul_ne_zero hn hn')).subset ?_).to_subtype
  rintro γ ⟨u, hu, e⟩ v i j
  have hk := Subgroup.mem_iInf.1 (hU ((hB.U u).1 hu))
  have := int_conj _ (x⁻¹ * (u : DA Δ) * x) hk h1 h2 v i j
  have e2 : (g : DA Δ) * x * (x⁻¹ * u * x) * ((g : DA Δ) * x)⁻¹ = (B.ι γ : DA Δ) := by
    rw [← e]
    change _ = (g : DA Δ) * u * (g : DA Δ)⁻¹
    group
  rw [e2, hB.ι] at this
  exact this
end UpperTheory.V.Z.Sym.Glob
